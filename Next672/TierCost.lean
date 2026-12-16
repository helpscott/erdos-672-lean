import Next672.Tier
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Next672
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Spectral OAI.NumberTheory.Beal.Weighted
open OAI.NumberTheory.Transcendence.Arith NumberField Real
open OAI.NumberTheory.Beal.Cyclic
open scoped Matrix BigOperators Classical
open Finset
open Step672 (mass mass_nonneg deposit deposit_nonneg metric size metric_det size_pos)

open Tier

lemma charge_total (b : Tier) (S : Finset ℕ) (pr : ∀ p ∈ S, p.Prime)
    {n : ℕ} (hn : n≤255) : ∑ p ∈ S, b.charge n p ≤ b.cost*n := by
  have de (m : ℕ) (hm : m≤n) := (Step672.deposits_le S pr m).trans (Step672.theta256 (hm.trans hn))
  have h2 : 2*((n/2:ℕ):ℝ) ≤ n := by exact_mod_cast (show 2*(n/2)≤n by omega)
  have h4 : 4*((n/4:ℕ):ℝ) ≤ n := by exact_mod_cast (show 4*(n/4)≤n by omega)
  cases b <;> simp only [charge,cost,sum_add_distrib,←mul_sum] <;>
    linarith only [h2,h4,de n le_rfl,de (n/2) (by omega),de (n/4) (by omega)]

namespace AP
variable (P : AP)
lemma single_quarter {p q : ℕ} (hw : P.IsPower q) (hq : 5 ≤ q)
    (hn : 12 ≤ P.n) (hp : p ∈ P.base) (h : P.e p=1) : 4*p ≤ P.n := by
  by_contra! e
  have pp : 4 ≤ p := by omega
  have pr := P.prime _ hp
  have u : P.n < p^2 := by nlinarith
  have f : P.n.factorial.factorization p ≤ 3 := by
    rw [Nat.factorization_factorial pr (Nat.log_lt_of_lt_pow P.n_pos.ne' u),
      show Ico (1:ℕ) 2 = {1} by decide,sum_singleton,pow_one]
    exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul pr.pos).mpr e)
  have := P.delete_bound hp
  have := P.vf_lower hw hp
  omega

lemma idle_cost (b : Tier) {p q : ℕ} (hw : P.IsPower q) (hq : b.bound≤q)
    (hn : 12 ≤ P.n) (hp : p ∈ P.base) (h : P.e p=1) :
    (1+bonus P.n (P.idx p))*P.wt p ≤ b.charge P.n p := by
  have hz := log_natCast_nonneg p
  have pl := P.primary_small hw hp (by have := b.two; omega)
  have h₁ : deposit P.n p = log p := ite_eq_left pl
  have h₂ := mul_le_mul_of_nonneg_right (bonus_bounds P.n_pos (P.idx_le p)).2 hz
  rw [wt,h,mass,Nat.cast_one,one_mul]
  cases b
  · rw [charge,h₁]
    linarith
  · have le := P.single_small hw hp hq h
    have t : deposit (P.n/2) p = log p := ite_eq_left (by omega)
    rw [charge,h₁,t];linarith
  · have le := P.single_quarter hw hq hn hp h
    have t : deposit (P.n/2) p = log p := ite_eq_left (by omega)
    have v : deposit (P.n/4) p = log p := ite_eq_left (by omega)
    rw [charge,h₁,t,v];linarith

lemma active_cost (b : Tier) {p q : ℕ} (hw : P.IsPower q) (hq : b.bound≤q)
    (hp : p ∈ P.base) (h : 2 ≤ P.e p) :
    P.wt p*log (b.feeRatio (P.e p)) ≤ b.charge P.n p := by
  have l := log_natCast_nonneg p
  by_cases ge : b.bound ≤ P.e p
  · have e : b.feeRatio (P.e p)=1 := by
      cases b <;> simp only [bound,feeRatio] at * <;> (try split_ifs) <;> rfl
    rw [e,log_one,mul_zero]
    exact b.charge_nonneg _ _
  have pl := P.primary_small hw hp (by omega)
  have t : deposit P.n p = log p := ite_eq_left pl
  have tv := deposit_nonneg (P.n/4) p
  have tu := deposit_nonneg (P.n/2) p
  cases b with
  | sq => exact False.elim (ge h)
  | cb =>
    have e : P.e p=2 := by simp only [bound] at ge;omega
    have u : log (32/27) ≤ 0.2 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<32/27)]
    rw [charge,t,wt,mass,e,show Tier.cb.feeRatio 2=32/27 by simp [feeRatio]]
    norm_num
    linarith only [mul_le_mul_of_nonneg_left u l,tu]
  | hi =>
    simp only [bound] at ge
    rw [charge,t,wt,mass,feeRatio,ite_eq_right ge]
    by_cases hp3 : 3 ≤ P.e p
    · have e : (P.e p:ℝ) ≤ 4 := by exact_mod_cast (show P.e p≤4 by omega)
      have u : log (27/25) ≤ 0.08 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<27/25)]
      rw [ite_eq_left hp3]
      linarith only [mul_le_mul_of_nonneg_left u (by positivity : (0:ℝ) ≤ P.e p*log p),
        mul_le_mul_of_nonneg_right e l,tu,tv]
    · have ee : P.e p=2 := by omega
      have le : 2*p≤P.n := by
        by_contra! a
        have := P.factorial_lt_two (P.prime p hp) a
        have := P.delete_bound hp
        have := P.vf_lower hw hp
        simp only [bound] at hq
        omega
      have t' : deposit (P.n/2) p = log p := ite_eq_left (by omega)
      have u : log (32/25) ≤ 0.28 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<32/25)]
      rw [t',ite_eq_right hp3,ee]
      norm_num
      linarith only [mul_le_mul_of_nonneg_left u l,tv]

end AP
end Next672
#print axioms Next672.AP.idle_cost
#print axioms Next672.AP.active_cost
#print axioms Next672.charge_total
