import Step672.LcmCheck
import Step672.Numeric
import Step672.Rough

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Step672
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Spectral OAI.NumberTheory.Beal.Weighted
open OAI.NumberTheory.Transcendence.Arith NumberField Real
open scoped Matrix BigOperators

lemma lcm_rough (m : ℕ) (hm : 0 < m) : log m.lcmUpto ≤ 3*(m:ℝ) := by
  have h1 : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have hp : (0:ℝ) < m := by positivity
  have h2 := log_le_sub_one_of_pos (show 0 < √(m:ℝ)/(8/3) by positivity)
  rw [log_div (by positivity) (by norm_num), log_sqrt hp.le] at h2
  have he : log (8/3) ≤ 1 := (log_le_iff_le_exp (by norm_num)).mpr (by linarith [exp_one_gt_d9])
  have h3 : log m ≤ 0.75 * √(m:ℝ) := by linarith
  have h4 : log 4 < 1.4 := by
    rw [show (4:ℝ) = 2^2 by norm_num,log_pow]
    norm_num
    linarith [log_two_lt_d9]
  rw [← Chebyshev.psi_eq_log_lcmUpto]
  apply (Chebyshev.psi_le h1).trans
  nlinarith only [mul_le_mul_of_nonneg_left h3 (sqrt_nonneg (m:ℝ)),
    mul_le_mul_of_nonneg_right h4.le hp.le, sq_sqrt hp.le, hp]

lemma lcm_sharp (m : ℕ) (hm : m < 185) : log m.lcmUpto ≤ 1.05*(m:ℝ) := by
  have h : (m.lcmUpto:ℝ) * 6^m ≤ (17:ℝ)^m :=
    by exact_mod_cast (show m.lcmUpto * 6^m ≤ 17^m from lcm_small ⟨m,hm⟩)
  have h0 : 0 < (m.lcmUpto:ℝ) := by exact_mod_cast Nat.lcmUpto_pos m
  have h1 : log (17/6) < 1.05 := by
    convert upper (17/6) 21 20 (by norm_num) (by norm_num) (by norm_num) using 1
    norm_num
  rw [log_div (by norm_num) (by norm_num)] at h1
  have hh := log_le_log (by positivity) h
  rw [log_mul (by positivity) (by positivity), log_pow, log_pow] at hh
  linarith only [hh, mul_le_mul_of_nonneg_right h1.le (Nat.cast_nonneg (α:=ℝ) m)]

lemma lcm_constants {n M : ℕ} (hn : 109 ≤ n) (hm : 0 < M) (hb : M^2 ≤ n^3) :
    ∃ c : ℝ, 0 ≤ c ∧ c ≤ 3 ∧ log M.sqrt.lcmUpto ≤ c*√(M:ℝ) ∧
      2*c*√(3*(n:ℝ)) ≤ 0.35*n := by
  have hM : (M.sqrt:ℝ) ≤ √(M:ℝ) := by
    have h : (M.sqrt:ℝ)^2 ≤ M := by rw [sq]; exact_mod_cast Nat.sqrt_le M
    simpa using (sqrt_le_sqrt h)
  by_cases h : 1024 ≤ n
  · refine ⟨3,by norm_num,le_rfl,(lcm_rough _ (Nat.sqrt_pos.mpr hm)).trans (by gcongr),?_⟩
    have h1 : (1024:ℝ) ≤ n := by exact_mod_cast h
    have h2 : √(3*(n:ℝ)) ≤ n/18 := by
      rw [sqrt_le_iff]
      constructor
      · positivity
      · nlinarith
    linarith
  · have hx : M.sqrt < 185 := by
      rw [Nat.sqrt_lt]
      have ht := hb.trans (Nat.pow_le_pow_left (show n ≤ 1023 by omega) 3)
      by_contra! h'
      have := Nat.pow_le_pow_left h' 2
      omega
    refine ⟨1.05,by norm_num,by norm_num,(lcm_sharp _ hx).trans (by gcongr),?_⟩
    have h1 : (109:ℝ) ≤ n := by exact_mod_cast hn
    have h2 : √(3*(n:ℝ)) ≤ n/6 := by
      rw [sqrt_le_iff]
      constructor
      · positivity
      · nlinarith
    linarith

lemma sqrt_top_upper {n M : ℕ} (hn : 109 ≤ n) (hb : M^2 ≤ n^3) :
    3*√(M:ℝ) ≤ n := by
  have h9 : 9*M ≤ n^2 := by
    rw [← Nat.pow_le_pow_iff_left (show 2 ≠ 0 by decide)]
    nlinarith only [hb,Nat.mul_le_mul_right (n^3) (show 81 ≤ n by omega)]
  have h : (9:ℝ)*M ≤ (n:ℝ)^2 := by exact_mod_cast h9
  have hs : √(M:ℝ) ≤ n/3 := by
    rw [sqrt_le_iff]
    exact ⟨by positivity,by linarith⟩
  linarith

lemma base_log_est {x : ℝ} (hx : 109 ≤ x) : log x ≤ 0.05*x := by
  have h0 : 0 < x := by linarith
  have h := log_le_sub_one_of_pos (show 0 < x/109 by positivity)
  rw [log_div h0.ne' (by norm_num)] at h
  linarith [log109]

end Step672
