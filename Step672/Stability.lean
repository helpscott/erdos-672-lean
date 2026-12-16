import Step672.Flags
import Mathlib.Analysis.Complex.ExponentialBounds

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Step672
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Spectral OAI.NumberTheory.Beal.Weighted
open OAI.NumberTheory.Transcendence.Arith NumberField Real
open scoped Matrix BigOperators

open Finset OAI.NumberTheory.Beal.Cyclic
open scoped Classical

lemma deposits_le (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (m : ℕ) :
    ∑ p ∈ S, deposit m p ≤ Chebyshev.theta m := by
  rw [Chebyshev.theta_eq_sum_primesLE_log]
  simp only [deposit,← Finset.sum_filter]
  apply sum_le_sum_of_subset_of_nonneg
  · intro p hp
    obtain ⟨hs,hl⟩ := mem_filter.mp hp
    exact Nat.mem_primesLE.mpr ⟨hl,hS p hs⟩
  · exact fun p _ _ => log_natCast_nonneg p

lemma log4_upper : log 4 < 1.4 := by
  rw [show (4:ℝ) = 2^2 by norm_num,log_pow]
  norm_num
  linarith [log_two_lt_d9]

lemma logn_lower {n : ℕ} (hn : 34 ≤ n) : 3.4 < log (n:ℝ) := by
  have h : (2:ℝ)^5 ≤ n := by norm_num; exact_mod_cast (show 32 ≤ n by omega)
  apply lt_of_lt_of_le _ (log_le_log (by norm_num) h)
  rw [log_pow]
  norm_num
  linarith [log_two_gt_d9]

lemma unique_target {z : Fin 2 → Gauss} (hz : z ≠ 0) {i j : ℕ}
    (hi : z 0 = -(i:Gauss)*z 1) (hj : z 0 = -(j:Gauss)*z 1) : i=j := by
  have hne : z 1 ≠ 0 := by
    intro h
    have h0 : z 0 = 0 := by rw [hi,h,mul_zero]
    apply hz
    funext x
    fin_cases x <;> simp [h,h0]
  exact_mod_cast (neg_injective (mul_right_cancel₀ hne (hi.symm.trans hj)))

lemma target_exists (z : Fin 2 → Gauss) (hz : z ≠ 0) (n : ℕ) :
    ∃ i ≤ n, ∀ j ≤ n, z 0 = -(j:Gauss)*z 1 → j = i := by
  by_cases h : ∃ i ≤ n, z 0 = -(i:Gauss)*z 1
  · obtain ⟨i,hi,hz'⟩ := h
    exact ⟨i,hi,fun j _ hj => unique_target hz hj hz'⟩
  · exact ⟨0,Nat.zero_le _,fun j hj hj' => (h ⟨j,hj,hj'⟩).elim⟩

namespace AP
variable (P : AP)

lemma sign_bound (b : Bool) {q : ℕ} (hw : P.IsPower q) (hq : 2 ≤ q)
    (z : Fin 2 → Gauss) (i : ℕ)
    (htgt : ∀ j ≤ P.n, z 0 = -(j:Gauss)*z 1 → j = i)
    (p : ℕ) (hp : p ∈ P.base) :
    P.wt p - deposit P.n p - 2*(if P.idx p = i then P.wt p else 0) ≤
      if (P.mark b p).cross z = 0 then -(P.mark b p).w/2 else (P.mark b p).w/2 := by
  have hw0 := P.wt_nonneg p
  have h0 := deposit_nonneg P.n p
  have hm : 0 ≤ (if P.idx p = i then P.wt p else 0) := by split <;> linarith
  by_cases h : 2 ≤ P.e p
  · have eq : P.mark b p = active b p (P.e p) (P.idx p) := ite_eq_left ⟨hp,h⟩
    rw [eq]
    by_cases hcr : (active b p (P.e p) (P.idx p)).cross z = 0
    · rw [ite_eq_left hcr]
      have he : P.idx p = i := by
        apply htgt _ (P.idx_le p)
        simp [active,Flag.cross,Flag.α] at hcr
        linear_combination -hcr
      rw [ite_eq_left he]
      change _ ≤ -(2*P.wt p)/2
      linarith
    · rw [ite_eq_right hcr]
      change _ ≤ (2*P.wt p)/2
      linarith
  · have he : P.e p = 1 := by have := P.e_pos hp; omega
    have hl : deposit P.n p = P.wt p := by
      have hp' : p ≤ P.n := P.primary_small hw hp (by omega)
      simp [deposit,hp',wt,he,mass]
    have hw' : (P.mark b p).w = 0 := by simp [mark,h,idle]
    simp only [hw',hl, neg_zero, zero_div, ite_self]
    linarith

lemma stable_lower (hL : 2*log P.n ≤ P.ht) :
    (P.n:ℝ) ≤ (P.n:ℝ)*(P.ht-log P.n) - Chebyshev.theta P.n - 2*P.ht := by
  have hn : (34:ℝ) ≤ P.n := by exact_mod_cast P.hn
  have h1 := Chebyshev.theta_le_log4_mul_x (show (0:ℝ) ≤ P.n by positivity)
  have h2 := mul_le_mul_of_nonneg_left hL (show 0 ≤ (P.n:ℝ)-2 by linarith)
  have h3 := mul_le_mul_of_nonneg_left (logn_lower P.hn).le (show 0 ≤ (P.n:ℝ)-4 by linarith)
  have h4 := mul_le_mul_of_nonneg_right log4_upper.le (show 0 ≤ (P.n:ℝ) by positivity)
  linarith

theorem balanced (b : Bool) {q : ℕ} (hw : P.IsPower q) (hq : 2 ≤ q) (hb : P.BigFactor) :
    Balanced (freq (limitT b P.n) (limit_gt b P.hn)) P.base (P.mark b) := by
  refine ⟨P.n, ?_, ?_⟩
  · simp only [Band.width, freq, one_div,inv_inv,inv_one]
    linarith [(limit_bounds b P.hn).2]
  intro z hz
  obtain ⟨i,hi,htgt⟩ := target_exists z hz P.n
  have hs := sum_le_sum (s:=P.base) (P.sign_bound b hw hq z i htgt)
  rw [sum_sub_distrib,sum_sub_distrib,← mul_sum] at hs
  apply le_trans _ hs
  linarith only [P.lower_mass, deposits_le _ P.prime P.n, P.wt_at i hi,
    P.stable_lower (P.ht_ge_two hw hb hq)]

end AP
end Step672
