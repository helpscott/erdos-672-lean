import Next672.OctLine
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Next672.Oct
open Finset

def below (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | k+1 => f k && below f k

lemma below_true {f : ℕ → Bool} {i k : ℕ} (h : below f k = true) (hi : i<k) : f i = true := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [below,Bool.and_eq_true] at h
    by_cases e : i=k
    · exact e.symm ▸ h.1
    exact ih h.2 (by omega)

def repair (k q hole b : ℕ) (f : ℕ → Bool) : Bool :=
  let w := b%255%q
  if w=0 then f b
  else if hole<k then f (plus k q b ((q-w) <<< (8*hole))) else true

variable {k q t : ℕ} [NeZero q]
theorem repair_true (hq : q≤64) (hk : k*(q-1)<255) (x b : ℕ → ZMod q)
    (hx : ∑ i ∈ range k, x i = 0) (ho : ∀ i < k, i≠t → x i=b i)
    (f : ℕ → Bool) (ht : repair k q t (code k b) f = true) :
    f (code k x) = true := by
  let d := x-b
  let u := ∑ i ∈ range k, b i
  have e : code k b%255%q=u.val := by
    rw [←ZMod.val_natCast,code_sum hk]
  have off (i : ℕ) (hi : i ∈ range k) (ne : i≠t) : d i=0 :=
    sub_eq_zero.mpr (ho i (mem_range.mp hi) ne)
  have ed : ∑ i ∈ range k, d i = -u := by
    simp only [d,u,Pi.sub_apply,sum_sub_distrib,hx,zero_sub]
  unfold repair at ht
  dsimp only at ht
  rw [e] at ht
  by_cases hole : t<k
  · rw [sum_eq_single_of_mem t (mem_range.mpr hole) off] at ed
    have v : code k d = (-u).val <<< (8*t) := by
      rw [pack_single _ hole,code]
      apply pack_eq
      intro i hi
      split
      · next h => rw [h,ed]
      · next h => rw [off i (mem_range.mpr hi) h,ZMod.val_zero]
    have a : code k x = plus k q (code k b) ((-u).val <<< (8*t)) := by
      rw [←v,code_plus hq,show b+d=x by dsimp only [d];abel]
    by_cases z : u.val=0
    · have t0 := ZMod.val_injective q (show u.val=(0:ZMod q).val by simpa using z)
      rw [ite_eq_left z] at ht
      have dm : code k d=0 := by rw [v,t0];simp
      rw [show x=b+d by dsimp only [d];abel,←code_plus hq,dm,←code_zero (q:=q) k,
        code_plus hq,add_zero]
      exact ht
    · rw [ite_eq_right z,ite_eq_left hole] at ht
      rw [a,neg_val,Nat.mod_eq_of_lt (by have := ZMod.val_lt u;omega : q-u.val<q)]
      exact ht
  · have a (i : ℕ) (hi : i<k) : x i=b i := ho i hi (by omega)
    have t0 : u=0 := (sum_congr rfl (fun i hi => (a i (mem_range.mp hi)).symm)).trans hx
    rw [t0,ZMod.val_zero,ite_eq_left rfl] at ht
    rwa [code_eq a]

namespace Key
def tests (K : Key) (n q : ℕ) (f : ℕ → Bool) : Bool :=
  below (fun j =>
    let w := K.headWord (n+1) j
    below (fun e => repair (n+1) q (K.hole j) (plus (n+1) q w (e*stripe (n+1))) f) q)
    (K.r+1)

theorem tests_true {K : Key} {P : AP} (h : K.Valid P.n q) (u : K.Padded P.n q)
    (hq : q≤64) (hk : (P.n+1)*(q-1)<255) (hw : P.IsPower q)
    (f : ℕ → Bool) (ht : K.tests P.n q f=true) :
    f (code (P.n+1) (K.net P.n q P.peak)) = true := by
  obtain ⟨j,l,e,he⟩ := line_of_ap h hw
  unfold tests at ht
  have b := below_true ht (Nat.lt_succ_of_le l)
  dsimp only at b
  have m := below_true b (ZMod.val_lt e)
  rw [head_eq h u l,show e.val*stripe (P.n+1)=code (P.n+1) (fun _=>e) by
    rw [stripe_mul];rfl,code_plus hq] at m
  exact repair_true hq hk _ _ (Necessary.net_sum K hw)
    (fun i hi => he i (Nat.le_of_lt_succ hi)) f m

end Key
end Next672.Oct
#print axioms Next672.Oct.repair_true
#print axioms Next672.Oct.Key.tests_true
