import Step672.PrimeCheck
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Step672
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Spectral OAI.NumberTheory.Beal.Weighted
open OAI.NumberTheory.Transcendence.Arith NumberField Real
open scoped Matrix BigOperators

/- Bounds on the few logarithms used below. The certificates are ordinary
natural/rational power comparisons, reduced inside the Lean kernel. -/
lemma upper (x : ℝ) (a b : ℕ) (hx : 0 < x) (hb : 0 < b)
    (h : x^b < (2.71828:ℝ)^a) : log x < (a:ℝ)/b := by
  have hc : (2.71828:ℝ) ≤ exp 1 := by linarith [exp_one_gt_d9]
  have h' := h.trans_le (pow_le_pow_left₀ (by norm_num) hc a)
  rw [exp_one_pow] at h'
  have h'' := (log_lt_iff_lt_exp (pow_pos hx _)).mpr h'
  rw [log_pow,mul_comm] at h''
  exact (lt_div_iff₀ (by positivity)).mpr h''

lemma lower (x : ℝ) (a b : ℕ) (hx : 0 < x) (hb : 0 < b)
    (h : (2.71829:ℝ)^a < x^b) : (a:ℝ)/b < log x := by
  have hc : exp 1 ≤ (2.71829:ℝ) := by linarith [exp_one_lt_d9]
  have h' := (pow_le_pow_left₀ (exp_pos 1).le hc a).trans_lt h
  rw [exp_one_pow] at h'
  have h'' := (lt_log_iff_exp_lt (pow_pos hx _)).mpr h'
  rw [log_pow,mul_comm] at h''
  exact (div_lt_iff₀ (by positivity)).mpr h''

lemma log11 : log 11 < 2.4 := by
  convert upper 11 12 5 (by norm_num) (by norm_num) (by norm_num) using 1
  norm_num

lemma log628 : log 6.28 > 1.83 := by
  convert lower 6.28 183 100 (by norm_num) (by norm_num) (by norm_num) using 1
  norm_num

lemma log34 : log 34 < 3.55 := by
  convert upper 34 71 20 (by norm_num) (by norm_num) (by norm_num) using 1
  norm_num

lemma log34low : log 34 > 3.5 := by
  convert lower 34 7 2 (by norm_num) (by norm_num) (by norm_num) using 1
  norm_num

lemma log38 : log 38 < 3.64 := by
  convert upper 38 91 25 (by norm_num) (by norm_num) (by norm_num) using 1
  norm_num

lemma log109 : log 109 < 4.7 := by
  convert upper 109 47 10 (by norm_num) (by norm_num) (by norm_num) using 1
  norm_num

lemma log101 : log 101 > 4.6 := by
  convert lower 101 23 5 (by norm_num) (by norm_num) (by norm_num) using 1
  norm_num

lemma log107 : log 107 > 14/3 := by
  convert lower 107 14 3 (by norm_num) (by norm_num) (by norm_num) using 1

lemma log257 : log 257 > 5.5 := by
  convert lower 257 11 2 (by norm_num) (by norm_num) (by norm_num) using 1
  norm_num

lemma log307 : log 307 > 5.7 := by
  convert lower 307 57 10 (by norm_num) (by norm_num) (by norm_num) using 1
  norm_num

lemma log92 : log (9/2) < 1.51 := by
  convert upper (9/2) 151 100 (by norm_num) (by norm_num) (by norm_num) using 1
  norm_num

lemma log163 : log (16/3) < 1.68 := by
  convert upper (16/3) 42 25 (by norm_num) (by norm_num) (by norm_num) using 1
  norm_num

lemma log256 : log 256 < 6 := by
  rw [show (256:ℝ) = 2^8 by norm_num,log_pow]
  norm_num
  linarith [log_two_lt_d9]

lemma gamma_lower : 2.35 < eulerMascheroniConstant + log (2*π) := by
  have h := eulerMascheroniSeq_lt_eulerMascheroniConstant 10
  rw [eulerMascheroniSeq, show (harmonic 10 : ℝ) = 7381/2520 by
        norm_num [harmonic_succ, harmonic_zero, show 10 = Nat.succ 9 from rfl]] at h
  have h' : log 6.28 ≤ log (2 * π) := log_le_log (by norm_num) (by linarith [pi_gt_d2])
  norm_num at h
  linarith [log11,log628]

lemma theta256 {m : ℕ} (hm : m ≤ 255) : Chebyshev.theta m ≤ (m:ℝ) := by
  have hc : primorial m * 3^m ≤ 8^m := primorial_small ⟨m,by omega⟩
  have hm' : (primorial m:ℝ) * 3^m ≤ (8:ℝ)^m := by exact_mod_cast hc
  rw [Chebyshev.theta_eq_log_primorial, Nat.floor_natCast]
  have hp : 0 < (primorial m:ℝ) := by exact_mod_cast primorial_pos m
  rw [log_le_iff_le_exp hp, ← exp_one_pow]
  have he : (8:ℝ) ≤ exp 1 * 3 := by linarith [exp_one_gt_d9]
  have ht := hm'.trans (pow_le_pow_left₀ (by norm_num) he m)
  rw [mul_pow] at ht
  exact le_of_mul_le_mul_right ht (by positivity)

end Step672
