import Step672.Rank

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Step672
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Spectral OAI.NumberTheory.Beal.Weighted
open OAI.NumberTheory.Transcendence.Arith NumberField Real
open scoped Matrix BigOperators

/-- An affine minorant in the real length variable. The two secant estimates
replace differentiation, keeping the check to a single endpoint per case. -/
lemma endpoint {m t h c b s u v x : ℝ}
    (hm : 0 < m) (hmx : m ≤ x) (hx : x ≤ 256) (ht : 0 ≤ t) (hb : b ≤ h)
    (hs : 0 < s) (hs' : s^2 ≤ m) (hu : 0 ≤ u) (hu' : m ≤ u^2) (hv : log m ≤ v)
    (hstart : (t*u-1)*(h-b) + v + 1 < m*(h-v-c))
    (hslope : 7 + 1/m + t*(h-b)/(2*s) ≤ h-c) :
    (t*√x-1)*(h-b)+log x+1 < x*(h-log x-c) := by
  have ht' : 0 ≤ t*(h-b) := mul_nonneg ht (sub_nonneg.mpr hb)
  have h0 : (t*√m-1)*(h-b)+log m+1 < m*(h-log m-c) := by
    have hsm : √m ≤ u := (sqrt_le_iff.mpr ⟨hu,hu'⟩)
    linarith only [hv,hstart,mul_le_mul_of_nonneg_left hsm ht',
      mul_le_mul_of_nonneg_left hv hm.le]
  have hl := log_inc hm hmx
  rw [div_eq_inv_mul] at hl
  have hsec : 2*s*(√x-√m) ≤ x-m := by
    have hs0 : s ≤ √m := (le_sqrt hs.le hm.le).mpr hs'
    have hsm : √m ≤ √x := sqrt_le_sqrt hmx
    have h' := mul_nonneg (sub_nonneg.mpr hs0) (sub_nonneg.mpr hsm)
    nlinarith only [h',sq_nonneg (√x-√m),sq_sqrt hm.le,sq_sqrt (hm.trans_le hmx).le]
  have hq : t*(h-b)*(√x-√m) ≤ t*(h-b)/(2*s)*(x-m) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hsec ht']
  rw [one_div] at hslope
  have hst := mul_le_mul_of_nonneg_right hslope (sub_nonneg.mpr hmx)
  linarith only [h0,xlog_inc hm hmx hx,hl,hq,hst]

lemma square_endpoint {x : ℝ} (hm : 109 ≤ x) (hx : x ≤ 256) :
    (rate false * √x - 1) * (11.4 - saving false) + log x + 1 <
      x*(11.4-log x-smallCost false) := by
  apply endpoint (s:=10) (u:=10.5) (v:=4.7) (by norm_num) hm hx <;>
    first | exact log109.le | norm_num [rate, saving, smallCost]

lemma cube_endpoint {x : ℝ} (hm : 38 ≤ x) (hx : x ≤ 256) :
    (rate true * √x - 1) * (14 - saving true) + log x + 1 <
      x*(14-log x-smallCost true) := by
  apply endpoint (s:=6) (u:=6.17) (v:=3.64) (by norm_num) hm hx <;>
    first | exact log38.le | norm_num [rate, saving, smallCost]

lemma high_endpoint {x : ℝ} (hm : 34 ≤ x) (hx : x ≤ 256) :
    (rate true * √x - 1) * (17.5 - saving true) + log x + 1 <
      x*(17.5-log x-smallCost true) := by
  apply endpoint (s:=5.5) (u:=5.9) (v:=3.55) (by norm_num) hm hx <;>
    first | exact log34.le | norm_num [rate, saving, smallCost]

lemma long_endpoint (b : Bool) {n : ℕ} (hn : 256 ≤ n) :
    (limitT b n - 1) * (2*log n - saving b) + log n + 1 <
      n * (2*log n - log n - log 4) := by
  have hn' : (256:ℝ) ≤ n := by exact_mod_cast hn
  have hu : 34 ≤ n := by omega
  have hlog : 4*log 4 ≤ log n := by
    have h : (4:ℝ)^4 ≤ n := by norm_num; exact hn
    have h' := log_le_log (by norm_num) h
    rw [log_pow] at h'
    norm_num at h'
    exact h'
  have hl := logn_lower hu
  have hs : 16 ≤ √(n:ℝ) := (le_sqrt (by norm_num) (by positivity)).mpr (by linarith)
  have ht : 2 * limitT b n < (3/4)*(n:ℝ) := by
    have ht' := mul_le_mul_of_nonneg_right (rate_bounds b).2 (sqrt_nonneg (n:ℝ))
    unfold limitT
    nlinarith [sq_sqrt (show 0 ≤ (n:ℝ) by positivity)]
  have hp := mul_nonneg (sub_nonneg.mpr (limit_gt b hu).le) (saving_ge b)
  linarith only [hl,hp,mul_lt_mul_of_pos_right ht (show 0 < log n by linarith),
    mul_le_mul_of_nonneg_left hlog (show 0 ≤ (n:ℝ) by positivity)]

end Step672
