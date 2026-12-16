import Step672.Endpoints
import OAI.NumberTheory.Beal.SpectralBound.Inequality

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Step672
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Spectral OAI.NumberTheory.Beal.Weighted
open OAI.NumberTheory.Transcendence.Arith NumberField Real
open scoped Matrix BigOperators

namespace AP
variable (P : AP)

lemma contradiction (b : Bool) {q : ℕ} (hw : P.IsPower q)
    (hq : 2 ≤ q) (hb : P.BigFactor) (ho : b = true → 3 ≤ q)
    {H c : ℝ} (hH : H ≤ P.ht) (hc : P.cost b ≤ c * P.n)
    (hg : (limitT b P.n - 1) * (H-saving b) + log P.n + 1 <
      P.n * (H-log P.n-c)) : False := by
  have h := P.necessary (@Spectral.inequality) b hw hq hb ho
  have hm : 0 ≤ (P.n:ℝ) - (limitT b P.n - 1) := by linarith [(limit_bounds b P.hn).2]
  linarith only [h,hc,hg,mul_nonneg hm (sub_nonneg.mpr hH)]

/-- No upper bounds on the progression or on the exponent. -/
theorem excluded {q : ℕ} (hb : P.BigFactor) (hq : 2 ≤ q)
    (cases : (q = 2 ∧ 109 ≤ P.n) ∨ (q = 3 ∧ 38 ≤ P.n) ∨ 5 ≤ q) :
    ¬ P.IsPower q := by
  intro hw
  by_cases ht : 256 ≤ P.n
  · exact P.contradiction false hw hq hb (by simp) (P.ht_ge_two hw hb hq)
      (P.total_cost false) (long_endpoint false ht)
  have hu : P.n ≤ 255 := by omega
  have hx : (P.n:ℝ) ≤ 256 := by exact_mod_cast (show P.n ≤ 256 by omega)
  rcases cases with (⟨rfl,hmin⟩|⟨rfl,hmin⟩|hmin)
  · exact P.contradiction false hw hq hb (by simp) (P.square_height hw hb hmin hu)
      (P.small_cost false hu) (square_endpoint (by exact_mod_cast hmin) hx)
  · exact P.contradiction true hw hq hb (by simp) (P.cube_height hw hb hmin hu)
      (P.small_cost true hu) (cube_endpoint (by exact_mod_cast hmin) hx)
  · exact P.contradiction true hw hq hb (fun _ => by omega) (P.high_height hw hb hmin)
      (P.small_cost true hu) (high_endpoint (by exact_mod_cast P.hn) hx)

end AP
end Step672
