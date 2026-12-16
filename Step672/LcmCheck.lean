import Step672.AP

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Step672
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Spectral OAI.NumberTheory.Beal.Weighted
open OAI.NumberTheory.Transcendence.Arith NumberField Real
open scoped Matrix BigOperators

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
lemma lcm_small : ∀ m : Fin 185, Nat.lcmUpto m * 6^(m:ℕ) ≤ 17^(m:ℕ) := by
  decide +kernel

end Step672
