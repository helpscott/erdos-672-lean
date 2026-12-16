import Step672.Stability
import Step672.Numeric

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Step672
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Spectral OAI.NumberTheory.Beal.Weighted
open OAI.NumberTheory.Transcendence.Arith NumberField Real
open scoped Matrix BigOperators

open Finset OAI.NumberTheory.Beal.Cyclic

def saving (b : Bool) : ℝ := if b then 0.48 else 0.30
def smallCost (b : Bool) : ℝ := if b then 0.7 else 1

lemma saving_ge (b : Bool) : 0 ≤ saving b := by cases b <;> norm_num [saving]

lemma scale_bound (b : Bool) {n : ℕ} (hn : 34 ≤ n) :
    2*log (limitT b n) - log ((n:ℝ)/2) -
      2*(eulerMascheroniConstant + log (2*π)) ≤ -2*saving b := by
  have ht : 0 < rate b := by linarith [(rate_bounds b).1]
  unfold limitT
  rw [log_mul ht.ne' (by positivity), log_sqrt (by positivity),
    log_div (by positivity) (by norm_num)]
  cases b
  · simp only [rate,saving,Bool.false_eq_true,ite_false]
    linarith [log163,log_two_lt_d9,gamma_lower]
  · simp only [rate,saving,ite_true]
    linarith [log92,log_two_lt_d9,gamma_lower]

lemma comparison_fee {T : ℝ} (ht : 1 < T) :
    (T-1)*(T/(T-1)*log T - log (T-1)) ≤ log T+1 := by
  have hp := sub_pos.mpr ht
  have ht' : 0 < T := by linarith
  have h := log_le_sub_one_of_pos (div_pos ht' hp)
  rw [log_div ht'.ne' hp.ne'] at h
  have h' := mul_le_mul_of_nonneg_left h hp.le
  rw [mul_sub, mul_sub, mul_div_cancel₀ _ hp.ne'] at h'
  rw [mul_sub, ← mul_assoc,mul_div_cancel₀ _ hp.ne']
  linarith

lemma rhs_estimate (b : Bool) {n : ℕ} (hn : 34 ≤ n) (L : ℝ) :
    let T := limitT b n
    let I := freq T (limit_gt b hn)
    I.width * (2*L - log ((n:ℝ)/2) + 2*I.len + 4*theta I) ≤
      2*((T-1)*(L-saving b) + log n + 1) := by
  let T := limitT b n
  let I := freq T (limit_gt b hn)
  have ht : 1 < T := limit_gt b hn
  have hle : log T ≤ log n :=
    log_le_log (by linarith) (limit_bounds b hn).2.le
  have hw : I.width = T-1 := by simp [I,Band.width,freq]
  have hl : I.len = log T := by simp [I,Band.len,freq]
  have hθ : 4 * theta I =
      2*(T/(T-1)*log T-log (T-1) - (eulerMascheroniConstant+log (2*π))) := by
    have hlog : log (2*π*exp 1) = log (2*π) + 1 := by
      rw [log_mul (by positivity) (by positivity), log_exp]
    simp only [theta,I,freq,one_div,inv_inv,hlog]
    ring
  change I.width * (2*L - _ + 2*I.len + 4*theta I) ≤ _
  rw [hw, hl, hθ]
  have h := mul_le_mul_of_nonneg_left (scale_bound b hn) (sub_pos.mpr ht).le
  unfold T at *
  linarith only [h, hle, comparison_fee ht]

namespace AP
variable (P : AP)

def cost (b : Bool) := ∑ p ∈ P.base, loss b P.n p

lemma total_cost (b : Bool) : P.cost b ≤ log 4 * P.n := by
  have ht := Chebyshev.theta_le_log4_mul_x (show 0 ≤ (P.n:ℝ) by positivity)
  have hd := deposits_le _ P.prime P.n
  cases b
  · simpa only [cost,loss,Bool.false_eq_true,ite_false] using hd.trans ht
  have hl : ((P.n/2:ℕ):ℝ) ≤ (P.n:ℝ) := by exact_mod_cast (show P.n/2 ≤ P.n by omega)
  have hd' := (deposits_le _ P.prime (P.n/2)).trans (Chebyshev.theta_mono hl)
  simp only [cost,loss,ite_true,sum_add_distrib,←mul_sum]
  linarith

lemma small_cost (b : Bool) (hn : P.n ≤ 255) : P.cost b ≤ smallCost b * P.n := by
  have hd := (deposits_le _ P.prime P.n).trans (theta256 hn)
  cases b
  · simpa [cost,loss,smallCost] using hd
  have hd' := (deposits_le _ P.prime (P.n/2)).trans (theta256 (by omega))
  have hl : 2*((P.n/2:ℕ):ℝ) ≤ (P.n:ℝ) := by exact_mod_cast (show 2*(P.n/2) ≤ P.n by omega)
  simp only [cost,loss,smallCost,ite_true,sum_add_distrib,←mul_sum]
  linarith

/-- The key scalar inequality forced by a putative perfect power. -/
theorem necessary (hsi : SpectralInequality)
    (b : Bool) {q : ℕ} (hw : P.IsPower q) (hq : 2 ≤ q) (hb : P.BigFactor)
    (ho : b = true → 3 ≤ q) :
    P.n * (P.ht - log P.n) - P.cost b ≤
    (limitT b P.n - 1)*(P.ht - saving b) + log P.n + 1 := by
  let I := freq (limitT b P.n) (limit_gt b P.hn)
  have hl := sum_le_sum (s:=P.base) (P.local_gain b hw hq ho)
  rw [← mul_sum, sum_sub_distrib] at hl
  have hh := frame_spectral hsi P.a P.d P.n P.hd (by have := P.hn; omega) P.cop
    I P.base (P.mark b) P.prime (P.mark_null b) (P.balanced b hw hq hb) (P.mark_fits b)
  rw [← P.cast_top] at hh
  have h := (hl.trans hh).trans (rhs_estimate b P.hn P.ht)
  exact le_trans (sub_le_sub P.lower_mass le_rfl) (le_of_mul_le_mul_left h (by norm_num))

end AP
end Step672
