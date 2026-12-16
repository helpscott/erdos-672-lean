import Next672.OctMod
import Next672.Columns
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace Next672.Oct
open Finset
variable {k u i n q p t : ℕ}

def ord (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | h+1, x => if x%p=0 then 1+ord p h (x/p) else 0

lemma ord_val (pr : p.Prime) {h x : ℕ} (hx : 0<x) (l : x<p^(h+1)) :
    ord p h x = x.factorization p := by
  induction h generalizing x with
  | zero =>
    rw [pow_one] at l
    rw [ord,Nat.factorization_eq_zero_of_lt l]
  | succ h ih =>
    rw [ord]
    split
    · next h0 =>
        have d := Nat.dvd_of_mod_eq_zero h0
        have hp := Nat.div_pos (Nat.le_of_dvd hx d) pr.pos
        have b : x/p < p^(h+1) := by
          rw [pow_succ'] at l
          apply Nat.lt_of_mul_lt_mul_left (a:=p);rwa [Nat.mul_div_cancel' d]
        rw [ih hp b]
        have e := Nat.factorization_mul pr.ne_zero hp.ne'
        rw [Nat.mul_div_cancel' d] at e
        rw [e,Finsupp.add_apply,pr.factorization_self]
    · next h0 => rw [Nat.factorization_eq_zero_of_not_dvd (fun d => h0 (Nat.mod_eq_zero_of_dvd d))]

def vf (p x : ℕ) :=
  x/p+x/p^2+x/p^3+x/p^4+x/p^5+x/p^6

lemma vf_val (pr : p.Prime) (l : n<128) : vf p n = n.factorial.factorization p := by
  by_cases hn : n=0
  · simp [hn,vf]
  have b := (show n<2^7 by omega).trans_le (Nat.pow_le_pow_left pr.two_le 7)
  rw [Nat.factorization_factorial pr (Nat.log_lt_of_lt_pow hn b)]
  norm_num [vf,sum_Ico_succ_top]

def small (n q p t i : ℕ) :=
  if n<t then 0 else if i=t then (q-(vf p t+vf p (n-t))%q)%q
  else ord p 6 (gap i t)%q

lemma neg_val [NeZero q] (x : ZMod q) : (-x).val=(q-x.val)%q := by
  conv_lhs => rw [show -x= (↑(q-x.val):ZMod q) by
    rw [Nat.cast_sub (ZMod.val_le x),ZMod.natCast_self,ZMod.natCast_zmod_val,zero_sub]]
  rw [ZMod.val_natCast]

lemma small_val [NeZero q] (pr : p.Prime) (l : n<128) (hi : i≤n) :
    small n q p t i = (column n q p t i).val := by
  unfold small column
  split
  · simp
  split
  · rw [neg_val,ZMod.val_natCast,vf_val pr (show t<128 by omega),
      vf_val pr (show n-t<128 by omega),indexFac,
      Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _),Finsupp.add_apply]
  · have sm : gap i t < p^(6+1) :=
      (show gap i t<2^(6+1) by unfold gap;omega).trans_le (Nat.pow_le_pow_left pr.two_le _)
    rw [ord_val pr (by unfold gap;omega) sm,ZMod.val_natCast]

def word (n q p t : ℕ) := pack (n+1) (small n q p t)
def changeCol (n q p a t : ℕ) := pack (n+1) (fun i => (a*small n q p t i)%q)

lemma word_eq [NeZero q] (pr : p.Prime) (l : n<128) (t : ℕ) :
    word n q p t = code (n+1) (column n q p t) :=
  pack_eq fun _ h => small_val pr l (Nat.le_of_lt_succ h)

lemma change_eq [NeZero q] (pr : p.Prime) (l : n<128) (a t : ℕ) :
    changeCol n q p a t =
      code (n+1) (fun i => (a:ZMod q)*column n q p t i) := by
  apply pack_eq
  intro i hi
  rw [small_val pr l (Nat.le_of_lt_succ hi),ZMod.val_mul,ZMod.val_natCast,Nat.mod_mul_mod]

lemma word_iff [NeZero q] (hq : q≤64) (pr : p.Prime) (l : n<128) :
    word n q p t = word n q p u ↔
      ∀ i ≤ n, column n q p t i=column n q p u i := by
  rw [word_eq pr l,word_eq pr l]
  exact ⟨fun h _ hi => code_inj hq h (Nat.lt_succ_of_le hi),
    fun h => code_eq (fun _ hi => h _ (Nat.le_of_lt_succ hi))⟩

end Next672.Oct
#print axioms Next672.Oct.word_iff
#print axioms Next672.Oct.change_eq
