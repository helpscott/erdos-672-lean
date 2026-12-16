import Step672.Statement
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Set.Card

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Step672
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Spectral OAI.NumberTheory.Beal.Weighted
open OAI.NumberTheory.Transcendence.Arith NumberField Real
open scoped Matrix BigOperators

open Finset

/- The equality in the following predicate is the membership part of
Set.IsAPOfLengthWith for natural numbers in FormalConjecturesForMathlib.
It suffices for the product identity. No import of a problem file containing
unproved statements is needed. -/
def FinsetForm (k l : ℕ) : Prop :=
  ∀ (s : Finset ℕ) (a d : ℕ), 0 < a → 0 < d → a.gcd d = 1 →
    (s : Set ℕ) = {a + i • d | (i : ℕ) (_ : (i : ℕ∞) < (k : ℕ∞))} →
    ∀ y : ℕ, (∏ i ∈ s, i) ≠ y^l

theorem NoPower.toFinset {k l : ℕ} (h : NoPower k l) : FinsetForm k l := by
  intro s a d ha hd hc hs y
  have he : s = (range k).image (fun i => a+i*d) := by
    ext x
    change x ∈ (s : Set ℕ) ↔ _
    rw [hs]
    simp
  have hi : Set.InjOn (fun i => a + i*d) ↑(range k) :=
    fun i _ j _ h' => Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel h')
  rw [he,prod_image hi]
  exact h a d ha hd hc y

theorem finset_long {k l : ℕ} (hk : 110 ≤ k) (hl : 2 ≤ l) : FinsetForm k l :=
  NoPower.toFinset (fun _ _ ha hd hc y => long_progressions ha hd hc hk hl y)

/-- All lengths using the explicit, separate literature inputs. -/
theorem finset_all_of_published (s : Published) :
    True ↔ ∀ k l : ℕ, l > 1 → k ≥ 4 → FinsetForm k l :=
  ⟨fun _ _ _ hl hk => (complete_of_short s.toShort hk hl).toFinset,fun _ => trivial⟩

end Step672
