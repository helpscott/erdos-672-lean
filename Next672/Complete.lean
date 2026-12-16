import Next672.Remaining1
import Next672.KFour

/-!
# Erdős problem 672

The product of four or more positive terms of a nonconstant arithmetic
progression with coprime initial term and common difference is never a
perfect power. No bound on the exponent, length or terms is assumed.
-/

set_option autoImplicit false
namespace Next672
open Finset

/-- The unrestricted natural-number statement. -/
theorem erdos_672 {a d k l : ℕ} (ha : 0 < a) (hd : 0 < d) (hc : Nat.gcd a d = 1)
    (hk : 4 ≤ k) (hl : 1 < l) (q : ℕ) :
    (∏ i ∈ range k, (a + i*d)) ≠ q^l :=
  equivalent_last.mpr four_cube k l hl hk a d ha hd hc q

/-- A version for finite sets. In this version the cardinality and the
injectivity of the enumeration need not be supplied by the caller. -/
theorem erdos_672_finset :
    True ↔ ∀ k l : ℕ, l > 1 → k ≥ 4 → Step672.FinsetForm k l :=
  finset_of_1 four_cube

/-- Explicit membership form, independent of the Formal Conjectures library. -/
theorem erdos_672_explicit :
    True ↔ ∀ k l : ℕ, l > 1 → k ≥ 4 → ∀ s : Finset ℕ, s.card = k →
      ∀ n : ℕ, n > 0 → ∀ d : ℕ, d > 0 → n.gcd d = 1 →
      (s : Set ℕ) = {n + i • d | (i : ℕ) (_ : (i : ℕ∞) < (k : ℕ∞))} →
      ∀ q : ℕ, ∏ i ∈ s, i ≠ q ^ l :=
  ⟨fun _ k l hl hk s _ n hn d hd h => erdos_672_finset.mp trivial k l hl hk s n d hn hd h,
    fun _ => trivial⟩
end Next672
#print axioms Next672.erdos_672
#print axioms Next672.erdos_672_finset
#print axioms Next672.erdos_672_explicit
