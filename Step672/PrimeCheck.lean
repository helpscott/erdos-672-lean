import Step672.AP

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Step672
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Spectral OAI.NumberTheory.Beal.Weighted
open OAI.NumberTheory.Transcendence.Arith NumberField Real
open scoped Matrix BigOperators

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
lemma primeCount256 : (Nat.primesLE 256).card = 54 := by decide +kernel
lemma primeCount306 : (Nat.primesLE 306).card = 62 := by decide +kernel
lemma primeCount100 : (Nat.primesLE 100).card = 25 := by decide +kernel
lemma primeCount106 : (Nat.primesLE 106).card = 27 := by decide +kernel
/-- A finite pure-integer certificate, computed by kernel reduction. -/
lemma primorial_small : ∀ m : Fin 256, primorial m * 3^(m:ℕ) ≤ 8^(m:ℕ) := by decide +kernel
end Step672
