import Next672.OctChar
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Next672.Oct
open Finset
namespace Key
variable {n q : ℕ} {K : Key}

def hole (K : Key) (j : ℕ) := if j=K.r then K.r else if j=0 then 0 else K.r-j
def line (K : Key) (q j i : ℕ) : ZMod q := if j=K.r then 0 else K.chi q (j+i)

lemma hole_ne {i j : ℕ} (hj : j<K.r) (hi : i<K.r) (off : i≠K.hole j) :
    ((j+i:ℕ) : ZMod K.r) ≠ 0 := by
  intro e
  have u := Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp e)
  unfold hole at off
  split_ifs at off <;> by_cases he : j+i<K.r
  all_goals first | omega | rw [Nat.mod_eq_of_lt he] at u;omega |
    rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)] at u;omega

variable [NeZero q]
theorem line_of_ap {P : AP} (h : K.Valid P.n q) (hw : P.IsPower q) :
    ∃ j ≤ K.r, ∃ e : ZMod q, ∀ i ≤ P.n, i≠K.hole j →
      K.net P.n q P.peak i = K.line q j i + e := by
  let _ : Fact (Nat.Prime K.r) := ⟨h.1⟩
  by_cases hd : (P.d:ZMod K.r)=0
  · have ha : (P.a:ZMod K.r)≠0 := by
      intro e
      have d := Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff _ _).mp e)
        ((ZMod.natCast_eq_zero_iff _ _).mp hd)
      rw [P.cop.gcd_eq_one] at d
      exact h.1.ne_one (Nat.dvd_one.mp d)
    refine ⟨K.r,le_rfl,K.chi q P.a,fun i hi _ => ?_⟩
    have a : (P.term i:ZMod K.r)=(P.a:ZMod K.r) := by simp [AP.term,hd]
    apply h.exp_inj
    rw [Necessary.row_term h hw hi (a.symm ▸ ha),a,line,ite_eq_left rfl,zero_add,h.label ha]
  · let j := ((P.a:ZMod K.r)/(P.d:ZMod K.r)).val
    have l : j<K.r := ZMod.val_lt _
    refine ⟨j,l.le,K.chi q P.d,fun i hi off => ?_⟩
    have nz := hole_ne l (hi.trans_lt h.2.1) off
    have a : (P.term i:ZMod K.r)=((j+i:ℕ):ZMod K.r)*(P.d:ZMod K.r) := by
      rw [AP.term,Nat.cast_add,Nat.cast_mul,Nat.cast_add,add_mul]
      dsimp only [j]
      rw [ZMod.natCast_zmod_val,div_mul_cancel₀ _ hd]
    have ne : (P.term i:ZMod K.r)≠0 := by rw [a];exact mul_ne_zero nz hd
    apply h.exp_inj
    rw [Necessary.row_term h hw hi ne,a,mul_pow,line,ite_eq_right l.ne,h.exp_add,h.label nz,h.label hd]

end Key
variable {k i j a q : ℕ}

lemma take_pack (v k : ℕ) : v%256^k=pack k (read v) := by
  induction k generalizing v with
  | zero => simp [pack,Nat.mod_one]
  | succ k ih =>
    rw [pack,pow_succ',← Nat.mod_add_div (v%(256*256^k)) 256,
      Nat.mod_mod_of_dvd v (dvd_mul_right _ _),Nat.mod_mul_right_div_self,ih]
    congr 1
    congr 1
    apply pack_eq
    intro i _
    rw [read_n,read_n,pow_succ',Nat.div_div_eq_div_mul]

def window (v k j : ℕ) := (v >>> (8*j))%256^k

lemma window_eq (v k j : ℕ) : window v k j=pack k (fun i => read v (j+i)) := by
  rw [window,take_pack]
  apply pack_eq
  intro i _
  rw [read,read,mul_add,Nat.shiftRight_add]

lemma pack_single (a : ℕ) (h : j<k) :
    a <<< (8*j) = pack k (fun i => if i=j then a else 0) := by
  rw [Nat.shiftLeft_eq,pow_mul,show 2^8=256 by rfl]
  induction k generalizing j with
  | zero => omega
  | succ k ih =>
    rw [pack]
    cases j with
    | zero => simp
    | succ j =>
      have e := ih (show j<k by omega)
      simp only [Ne.symm (Nat.succ_ne_zero _),ite_false,Nat.succ.injEq,zero_add]
      rw [pow_succ,←mul_assoc,e,mul_comm]

namespace Key
variable {n : ℕ} {K : Key}

def Padded (K : Key) (n q : ℕ) : Prop :=
  (∀ i : Fin K.r, read K.tab i < q) ∧
  (∀ i : Fin (n+1), read K.tab (K.r+i.val) = read K.tab i)
instance (K : Key) (n q : ℕ) : Decidable (K.Padded n q) := by unfold Padded;infer_instance

def headWord (K : Key) (k j : ℕ) := if j=K.r then 0 else window K.tab k j

lemma head_eq [NeZero q] (h : K.Valid n q) (u : K.Padded n q) (l : j≤K.r) :
    K.headWord (n+1) j = code (n+1) (K.line q j) := by
  by_cases eq : j=K.r
  · simp [headWord,line,code,eq]
  rw [headWord,ite_eq_right eq,window_eq,code]
  apply pack_eq
  intro i hi
  have b := h.2.1
  rw [line,ite_eq_right eq,chi,digit,ZMod.val_natCast,
    Nat.mod_eq_of_lt (u.1 ⟨_,Nat.mod_lt (j+i) h.1.pos⟩)]
  change read K.tab (j+i) = read K.tab ((j+i)%K.r)
  by_cases hj : j+i<K.r
  · rw [Nat.mod_eq_of_lt hj]
  rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega : j+i-K.r<K.r)]
  have e := u.2 ⟨j+i-K.r,by omega⟩
  dsimp only at e
  rwa [Nat.add_sub_of_le (by omega : K.r ≤ j+i)] at e

end Key
end Next672.Oct
#print axioms Next672.Oct.Key.line_of_ap
#print axioms Next672.Oct.Key.head_eq
