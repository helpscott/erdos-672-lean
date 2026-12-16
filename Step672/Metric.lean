import Step672.Frame

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Step672
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Spectral OAI.NumberTheory.Beal.Weighted
open OAI.NumberTheory.Transcendence.Arith NumberField Real
open scoped Matrix BigOperators

lemma metric_quad (F : Flag) {i : ℕ} (hx : F.α 0 = -(i : ℤ)) (hy : F.α 1 = 1)
    (n S : ℝ) :
    let u : Fin 2 → ℂ := fun j => (F.α j : ℂ)
    (u ᵥ* (metric n S)⁻¹) ⬝ᵥ u =
      (↑((((i:ℝ)^2+(n-i)^2)*S) / (n*S)^2) : ℂ) := by
  dsimp only
  rw [Matrix.inv_def, metric_det, Ring.inverse_eq_inv, Matrix.adjugate_fin_two]
  simp [dotProduct, Matrix.vecMul, Fin.sum_univ_two, hx, hy, metric, div_eq_mul_inv]
  ring

lemma metric_fee_le (F : Flag) {i n : ℕ} {S : ℝ} (hx : F.α 0 = -(i : ℤ)) (hy : F.α 1 = 1)
    (hn : 0 < n) (hi : i ≤ n) (hs : 0 < S) :
    F.fee (metric n S) ≤ log n / 2 := by
  have hn' : 0 < (n:ℝ) := by positivity
  have hi' : (i:ℝ) ≤ n := by exact_mod_cast hi
  let Q : ℝ := (i:ℝ)^2 + ((n:ℝ)-i)^2
  have hq : 0 < Q := by
    unfold Q
    have : 0 ≤ (i:ℝ)*((n:ℝ)-i) := mul_nonneg (by positivity) (by linarith)
    nlinarith [sq_nonneg ((n:ℝ)-2*i),sq_pos_of_pos hn']
  have hle : Q ≤ (n:ℝ)^2 := by
    unfold Q
    nlinarith [mul_nonneg (show 0 ≤ (i:ℝ) by positivity) (sub_nonneg.mpr hi')]
  unfold Flag.fee
  dsimp only
  rw [metric_det, metric_quad F hx hy, Complex.norm_of_nonneg (sq_nonneg _),
    Complex.norm_of_nonneg]
  · change log (((n:ℝ)*S)^2) / 4 + log ((Q*S)/((n:ℝ)*S)^2) / 2 ≤ _
    have hf : log Q ≤ log ((n:ℝ)^2) := log_le_log hq hle
    rw [log_pow] at hf
    rw [log_div (by positivity) (by positivity), log_pow, log_mul hn'.ne' hs.ne',
      log_mul hq.ne' hs.ne']
    norm_num at hf ⊢
    linarith
  · exact le_of_lt (div_pos (mul_pos hq hs) (by positivity))

lemma metric_height (a d n : ℕ) (hd : 0 < d) (hn : 2 ≤ n) :
    log ((n:ℝ) * size a d n) - 2*log n ≤
      2*log ((a:ℝ) + n*d) - log ((n:ℝ)/2) := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have had : (2:ℝ) ≤ (n:ℝ)*d := by nlinarith
  have ha : 0 ≤ (a:ℝ) := by positivity
  have hsize : size a d n ≤ 2*((a:ℝ)+n*d)^2 := by
    unfold size
    nlinarith [mul_nonneg ha (show (0:ℝ) ≤ (n:ℝ)*d by positivity),
      (show (4:ℝ) ≤ ((n:ℝ)*d)^2 by nlinarith)]
  have hs := size_pos a d n
  have h := log_le_log hs hsize
  rw [log_mul (by norm_num) (by positivity), log_pow] at h
  rw [log_mul (by positivity) hs.ne', log_div (by positivity) (by norm_num)]
  norm_num at h ⊢
  linarith

end Step672
