import Next672.FeeBonus
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace Next672
open Real Finset
open Step672 (mass)
namespace AP
variable (P : AP)

lemma enhanced_product :
    P.n.factorial * P.top^P.n * P.term 0 ≤ P.n^P.n * P.total := by
  have h : (∏ i ∈ range P.n, (i+1)*P.top) ≤
      ∏ i ∈ range P.n, P.n*P.term (i+1) := by
    refine prod_le_prod (fun i hi => ?_)
    have hi' := mem_range.mp hi
    unfold top term
    nlinarith [Nat.mul_le_mul_right P.a (show i+1 ≤ P.n from hi')]
  rw [prod_mul_distrib,prod_range_add_one_eq_factorial,prod_const,card_range,
      prod_mul_distrib,prod_const,card_range] at h
  rw [total,prod_range_succ',←mul_assoc]
  exact Nat.mul_le_mul_right _ h

lemma enhanced_total :
    log P.n.factorial + (P.n:ℝ)*(P.ht-log P.n) + log (P.term 0) ≤ log P.total := by
  have hi : (P.n.factorial:ℝ)*(P.top:ℝ)^P.n*(P.term 0:ℝ) ≤ (P.n:ℝ)^P.n*P.total := by
    exact_mod_cast P.enhanced_product
  have := P.top_pos
  have := P.n_pos
  have := P.total_pos
  have := P.term_pos 0
  have hfact := Nat.factorial_pos P.n
  have hl := log_le_log (by positivity) hi
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_pow, log_pow] at hl
  unfold ht
  linarith

lemma enhanced_mass :
    (P.n:ℝ) * (P.ht - log P.n) + log (P.term 0) ≤ ∑ p ∈ P.base, P.wt p := by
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
  linarith only [h,P.enhanced_total]


def loadAt (i : ℕ) := ∑ p ∈ P.base, if P.idx p = i then P.wt p else 0

lemma pay_zero : P.loadAt 0 ≤ log (P.term 0) := by
  apply le_trans _ (log_primes_le (P.term_pos 0) P.base)
  apply sum_le_sum
  intro p _
  split
  · next h => simp only [wt,e,h];exact le_rfl
  · exact Step672.mass_nonneg ..

lemma load_sum (f : ℕ → ℝ) :
    (∑ i ∈ range (P.n+1), f i*P.loadAt i) = ∑ p ∈ P.base, f (P.idx p)*P.wt p := by
  simp only [loadAt,mul_sum,mul_ite,mul_zero]
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  rw [sum_ite_eq,ite_eq_left (mem_range.mpr (Nat.lt_succ_of_le (P.idx_le p)))]

lemma tail_mass : (P.n:ℝ)*(P.ht-log P.n) ≤ ∑ i ∈ range P.n, P.loadAt (i+1) := by
  have e := P.load_sum (fun _ => 1)
  simp only [one_mul] at e
  rw [sum_range_succ'] at e
  linarith only [P.enhanced_mass,P.pay_zero,e]

theorem weighted_mass (hn : 10 ≤ P.n) :
    (1.2*P.n-0.02)*P.ht - (21/16)*P.n*log P.n ≤
      ∑ p ∈ P.base, (1+bonus P.n (P.idx p))*P.wt p := by
  have h : ∑ i ∈ range P.n, (5/16-bonus P.n (i+1))*P.loadAt (i+1) ≤
      ∑ i ∈ range P.n, (5/16-bonus P.n (i+1))*P.ht := by
    refine sum_le_sum ?_
    intro i hi
    have le := Nat.succ_le_of_lt (mem_range.mp hi)
    exact mul_le_mul_of_nonneg_left (P.wt_at _ le)
      (sub_nonneg.mpr (bonus_bounds P.n_pos le).2)
  have eq := P.load_sum (bonus P.n)
  rw [sum_range_succ'] at eq
  have l := bonus_sum _ hn
  rw [sum_range_succ'] at l
  have z : bonus P.n 0 = 0 := by simp [bonus,sag]
  rw [z,zero_mul,add_zero] at eq
  rw [z,add_zero] at l
  simp only [sub_mul,sum_sub_distrib,←mul_sum,sum_const,card_range,nsmul_eq_mul,←sum_mul] at h
  simp only [add_mul,one_mul,sum_add_distrib]
  rw [←eq]
  linarith only [h,P.tail_mass,P.lower_mass,mul_le_mul_of_nonneg_right l P.ht_pos.le]

end AP
end Next672
#print axioms Next672.AP.weighted_mass
