import Step672.AP

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Step672
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Spectral OAI.NumberTheory.Beal.Weighted
open OAI.NumberTheory.Transcendence.Arith NumberField Real
open scoped Matrix BigOperators

open Finset
namespace AP
variable (P : AP)

lemma dist_dvd {p : ℕ} (hp : p ∈ P.base) {i : ℕ} (hi : i ≤ P.n) :
    p ^ (P.term i).factorization p ∣ P.term (P.idx p) :=
  ((P.prime p hp).pow_dvd_iff_le_factorization (P.term_pos _).ne').mpr (P.max_e p i hi)

lemma dist_left {p : ℕ} (hp : p ∈ P.base) {i : ℕ} (hi : i < P.idx p) :
    (P.term i).factorization p ≤ (P.idx p - i).factorization p := by
  have h := Nat.dvd_sub (P.dist_dvd hp (hi.le.trans (P.idx_le p))) (Nat.ordProj_dvd _ _)
  rw [term,term,Nat.add_sub_add_left,← Nat.sub_mul] at h
  have hc := ((P.prime p hp).coprime_iff_not_dvd.mpr (P.not_dvd_step hp)).pow_left
    ((P.term i).factorization p)
  exact ((P.prime p hp).pow_dvd_iff_le_factorization (Nat.sub_ne_zero_of_lt hi)).mp
    (hc.dvd_of_dvd_mul_right h)

lemma dist_right {p : ℕ} (hp : p ∈ P.base) {i : ℕ} (hi : i ≤ P.n) (hj : P.idx p < i) :
    (P.term i).factorization p ≤ (i - P.idx p).factorization p := by
  have h := Nat.dvd_sub (Nat.ordProj_dvd _ _) (P.dist_dvd hp hi)
  rw [term,term,Nat.add_sub_add_left,← Nat.sub_mul] at h
  have hc := ((P.prime p hp).coprime_iff_not_dvd.mpr (P.not_dvd_step hp)).pow_left
    ((P.term i).factorization p)
  exact ((P.prime p hp).pow_dvd_iff_le_factorization (Nat.sub_ne_zero_of_lt hj)).mp
    (hc.dvd_of_dvd_mul_right h)

lemma sum_factorial (m p : ℕ) :
    ∑ i ∈ range m, (i+1).factorization p = m.factorial.factorization p := by
  rw [← prod_range_add_one_eq_factorial m,
    Nat.factorization_prod_apply (by intros; omega)]

/-- Delete one maximal valuation, comparing the remaining terms on
both sides of it with their index distances. -/
theorem delete_bound {p : ℕ} (hp : p ∈ P.base) :
    P.total.factorization p ≤ P.e p + P.n.factorial.factorization p := by
  let j := P.idx p
  have hj : j ≤ P.n := P.idx_le p
  let f i := (P.term i).factorization p
  have left : ∑ i ∈ range j, f i ≤ j.factorial.factorization p := by
    rw [← sum_range_reflect f j, ← sum_factorial]
    apply sum_le_sum
    intro i hi
    rw [mem_range] at hi
    have h := P.dist_left hp (show j-1-i < j by omega)
    change f (j-1-i) ≤ (j-(j-1-i)).factorization p at h
    rw [show j-(j-1-i) = i+1 by omega] at h
    exact h
  have right : ∑ i ∈ range (P.n-j), f (j+1+i) ≤ (P.n-j).factorial.factorization p := by
    rw [← sum_factorial]
    apply sum_le_sum
    intro i hi
    rw [mem_range] at hi
    have h := P.dist_right hp (show j+1+i ≤ P.n by omega) (show j < j+1+i by omega)
    change f (j+1+i) ≤ (j+1+i-j).factorization p at h
    rw [show j+1+i-j = i+1 by omega] at h
    exact h
  have hf := Nat.factorial_mul_factorial_dvd_factorial hj
  have h := (Nat.factorization_le_iff_dvd
    (Nat.mul_ne_zero (Nat.factorial_ne_zero j) (Nat.factorial_ne_zero (P.n-j)))
    (Nat.factorial_ne_zero P.n)).mpr hf p
  rw [Nat.factorization_mul (Nat.factorial_ne_zero j) (Nat.factorial_ne_zero (P.n-j)),
    Finsupp.add_apply] at h
  rw [P.vf_total]
  change ∑ i ∈ range (P.n+1), f i ≤ f j + P.n.factorial.factorization p
  rw [show P.n+1 = (j+1)+(P.n-j) by omega, sum_range_add, sum_range_succ]
  omega

lemma factorial_lt_two {p : ℕ} (hp : p.Prime) (hn : P.n < 2*p) :
    P.n.factorial.factorization p < 2 := by
  have h : P.n < p^2 := by nlinarith [hp.two_le]
  rw [Nat.factorization_factorial hp (Nat.log_lt_of_lt_pow P.n_pos.ne' h),
    show Ico (1:ℕ) 2 = {1} by decide, sum_singleton, pow_one]
  exact (Nat.div_lt_iff_lt_mul hp.pos).mpr hn

lemma large_prime_eq {p : ℕ} (hp : p ∈ P.base) (h : P.n < p) :
    P.total.factorization p = P.e p := by
  have hd := P.delete_bound hp
  rw [Nat.factorization_factorial_eq_zero_of_lt h,add_zero] at hd
  exact le_antisymm hd (P.v_ge_e p)

end AP
end Step672
