import Next672.Complete

/-!
# Erdős problem 672

A primitive arithmetic progression of positive integers, with positive common
difference and at least four terms, cannot have a perfect power as its product.

The proof is assembled in `Next672.erdos_672`. Its finite-set variant is
`Next672.erdos_672_explicit`. This entry point uses the indexed product.
-/

namespace Erdos672

/-- The common difference and the first term are both positive. The exponent
is an arbitrary natural number greater than one. -/
theorem product_ne_power {a d k l : ℕ} (ha : 0 < a) (hd : 0 < d)
    (hcop : Nat.gcd a d = 1) (hk : 4 ≤ k) (hl : 1 < l) (y : ℕ) :
    (∏ i ∈ Finset.range k, (a + i * d)) ≠ y ^ l :=
  Next672.erdos_672 ha hd hcop hk hl y

end Erdos672
