import Erdos672

/-! Type and transitive axiom checks for the complete statement and its main reductions. -/

#check Erdos672.product_ne_power
#check Next672.erdos_672_explicit

example (a d k l : ℕ) :
    0 < a → 0 < d → a.gcd d = 1 → 4 ≤ k → 2 ≤ l →
    ∀ y : ℕ, (∏ i ∈ Finset.range k, (a + i * d)) ≠ y ^ l :=
  fun ha hd hc hk hl y => Erdos672.product_ne_power ha hd hc hk hl y

#print axioms Erdos672.product_ne_power
#print axioms Next672.erdos_672
#print axioms Next672.erdos_672_explicit
#print axioms Next672.equivalent_last
#print axioms Next672.four_cube
#print axioms Next672.K6.rational_sextic
#print axioms Next672.C150.no150
#print axioms Next672.any_from_23
#print axioms Next672.new_range
#print axioms Step672.prime_range
#print axioms OAI.NumberTheory.Beal.Spectral.inequality
