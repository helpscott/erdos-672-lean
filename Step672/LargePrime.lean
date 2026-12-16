import Step672.Parity
import Step672.Bertrand
import Step672.LcmEst
import Step672.Exclude

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Step672
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Spectral OAI.NumberTheory.Beal.Weighted
open OAI.NumberTheory.Transcendence.Arith NumberField Real
open scoped Matrix BigOperators

/-- The increase in n log M beats the error from prime powers up to √M. -/
lemma absorb_sqrt {x y c : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hc : 0 ≤ c) (hyx : c*√y ≤ x) :
    2*c*√y ≤ 2*c*√(3*x) + x * max 0 (log y-log x-log 3) := by
  rcases le_or_gt (√y) (√(3*x)) with h|h
  · have h1 := mul_le_mul_of_nonneg_left h (show 0 ≤ 2*c by positivity)
    exact h1.trans (le_add_of_nonneg_right (mul_nonneg hx.le (le_max_left _ _)))
  have h1 := log_le_sub_one_of_pos (show 0 < √(3*x)/√y by positivity)
  rw [log_div (by positivity) (by positivity), log_sqrt (by positivity),
    log_sqrt hy.le,log_mul (by norm_num) hx.ne'] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 (sqrt_nonneg y)
  rw [mul_sub,mul_sub,mul_div_cancel₀ _ (by positivity)] at h2
  have hh : 2*√y - 2*√(3*x) ≤ √y * max 0 (log y-log x-log 3) := by
    linarith only [h2,mul_le_mul_of_nonneg_left (le_max_right 0 (log y-log x-log 3))
      (sqrt_nonneg y)]
  linarith only [mul_le_mul_of_nonneg_left hh hc,
    mul_le_mul_of_nonneg_right hyx (le_max_left 0 (log y-log x-log 3))]

namespace AP
variable (P : AP)
theorem big_square (hw : P.IsPower 2) (hn : 109 ≤ P.n) : P.BigFactor := by
  by_contra hb
  have hn' : (109:ℝ) ≤ P.n := by exact_mod_cast hn
  have hx : 0 < (P.n:ℝ) := by positivity
  have hy : 0 < (P.top:ℝ) := by exact_mod_cast P.top_pos
  obtain ⟨c,hc,hc',hl,he⟩ := lcm_constants hn P.top_pos (P.top_small hb)
  have h0 := absorb_sqrt hx hy hc
    ((mul_le_mul_of_nonneg_right hc' (sqrt_nonneg _)).trans (sqrt_top_upper hn (P.top_small hb)))
  have h1 : log P.n.factorial + (P.n:ℝ)*log 3 ≤ log P.total := by
    have hf := Nat.factorial_pos P.n
    have ha : (P.n.factorial:ℝ)*3^P.n ≤ P.total := by exact_mod_cast P.square_min_total hw hb
    have h := log_le_log (by positivity) ha
    rwa [log_mul (by positivity) (by positivity),log_pow] at h
  have h2 : log P.n.factorial + (P.n:ℝ)*log 3 +
       (P.n:ℝ)*max 0 (log P.top-log P.n-log 3) ≤ log P.total := by
    rcases le_total (log P.top-log P.n-log 3) 0 with h|h
    · simpa [max_eq_left h]
    rw [max_eq_right h]
    have hh := P.log_total_lower
    unfold ht at hh
    linarith only [hh]
  have h3 : 0.4 < log 3 - log 2 := by linarith [log_three_gt_d9,log_two_lt_d9]
  linarith only [mul_lt_mul_of_pos_left h3 hx, P.square_log_bound hw, h2, h0, hl, he, base_log_est hn']

theorem no_power {q : ℕ} (hq : 2 ≤ q)
    (cases : (q = 2 ∧ 109 ≤ P.n) ∨ (q = 3 ∧ 38 ≤ P.n) ∨ 5 ≤ q) :
    ¬ P.IsPower q := by
  intro hw
  have hb : P.BigFactor := by
    by_cases h : q = 2
    · subst q
      exact P.big_square hw (by omega)
    exact P.big_odd hw (by omega)
  exact P.excluded hb hq cases hw
end AP
end Step672
