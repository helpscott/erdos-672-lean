import Step672.Deletion

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Step672
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Spectral OAI.NumberTheory.Beal.Weighted
open OAI.NumberTheory.Transcendence.Arith NumberField Real
open scoped Matrix BigOperators

open Finset

lemma log_primeFactors {u : ℕ} (hu : 0 < u) :
    ∑ p ∈ u.primeFactors, mass p (u.factorization p) = log u := by
  have hprod : (∏ p ∈ u.primeFactors, (p:ℝ)^(u.factorization p)) = u := by
    exact_mod_cast (Nat.prod_primeFactors_pow_factorization hu.ne').symm
  have hp (p : ℕ) (hp : p ∈ u.primeFactors) : (p:ℝ)^(u.factorization p) ≠ 0 := by
    have := (Nat.mem_primeFactors.mp hp).1.pos
    positivity
  have h := Real.log_prod (f := fun p : ℕ => (p:ℝ)^(u.factorization p)) hp
  rw [hprod] at h
  simpa only [mass,log_pow] using h.symm

lemma log_primes_le {u : ℕ} (hu : 0 < u) (S : Finset ℕ) :
    ∑ p ∈ S, mass p (u.factorization p) ≤ log u := by
  rw [← log_primeFactors hu]
  calc
    _ = ∑ p ∈ S ∩ u.primeFactors, mass p (u.factorization p) := by
      symm
      apply sum_subset (inter_subset_left ..)
      intro p hp h
      have h0 : u.factorization p = 0 := by
        by_contra hne
        apply h
        rw [mem_inter, ← Nat.support_factorization, Finsupp.mem_support_iff]
        exact ⟨hp,hne⟩
      simp [h0,mass]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (inter_subset_right ..) (fun _ _ _ => mass_nonneg ..)

namespace AP
variable (P : AP)

lemma wt_le (p : ℕ) : P.wt p ≤ P.ht := by
  have hm : (p:ℝ)^(P.e p) ≤ P.top := by exact_mod_cast P.prime_power_le p
  by_cases h : p = 0
  · subst p; simp [wt,mass,P.ht_pos.le]
  have hl := log_le_log (by positivity) hm
  rwa [log_pow] at hl

lemma wt_at (i : ℕ) (hi : i ≤ P.n) :
    ∑ p ∈ P.base, (if P.idx p = i then P.wt p else 0) ≤ P.ht := by
  refine le_trans ?_ ((log_primes_le (P.term_pos i) P.base).trans
    (log_le_log (by exact_mod_cast P.term_pos i) (by exact_mod_cast P.term_le hi)))
  apply sum_le_sum
  intro p hp
  split
  · next h => simp only [wt,e,h]; exact le_rfl
  · exact mass_nonneg ..

lemma elementary_product :
    P.n.factorial * P.top^P.n ≤ P.n^P.n * P.total := by
  have h : (∏ i ∈ range P.n, (i+1)*P.top) ≤
      ∏ i ∈ range P.n, P.n*P.term (i+1) := by
    refine prod_le_prod (fun i hi => ?_)
    have hi' := mem_range.mp hi
    unfold top term
    nlinarith [Nat.mul_le_mul_right P.a (show i+1 ≤ P.n from hi')]
  rw [prod_mul_distrib,prod_range_add_one_eq_factorial,prod_const,card_range,
      prod_mul_distrib,prod_const,card_range] at h
  apply h.trans
  rw [total,prod_range_succ']
  exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (P.term_pos 0))

lemma log_total_lower :
    log P.n.factorial + (P.n:ℝ)*(P.ht-log P.n) ≤ log P.total := by
  have hi : (P.n.factorial:ℝ)*(P.top:ℝ)^P.n ≤ (P.n:ℝ)^P.n*P.total := by
    exact_mod_cast P.elementary_product
  have := P.top_pos
  have := P.n_pos
  have := P.total_pos
  have hfact := Nat.factorial_pos P.n
  have hl := log_le_log (by positivity) hi
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_pow, log_pow] at hl
  unfold ht
  linarith

lemma lower_mass :
    (P.n:ℝ) * (P.ht - log P.n) ≤ ∑ p ∈ P.base, P.wt p := by
  have h : log P.total ≤
      (∑ p ∈ P.base, P.wt p) + log P.n.factorial := by
    rw [← log_primeFactors P.total_pos]
    refine le_trans ?_ (add_le_add le_rfl
      (log_primes_le (Nat.factorial_pos P.n) P.base))
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro p hp
    have hd : (P.total.factorization p:ℝ) ≤ (P.e p:ℝ) + P.n.factorial.factorization p := by
      exact_mod_cast P.delete_bound hp
    simpa only [wt,mass, add_mul] using mul_le_mul_of_nonneg_right hd (log_natCast_nonneg p)
  linarith only [h,P.log_total_lower]

lemma card_lower :
    (P.n:ℝ) * (P.ht - log P.n) ≤ P.base.card * P.ht := by
  apply P.lower_mass.trans
  simpa using (sum_le_sum (s := P.base) (f := P.wt) (g := fun _ => P.ht)
    (fun p _ => P.wt_le p))

end AP
end Step672
