import Step672
import Next672.High
import Next672.Endpoints

/-! Short-range obligations after the uniform large-exponent argument. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000

namespace Next672
open Step672 Finset

theorem all_high {k q : ℕ} (hk : 4 ≤ k) (hq : 53 ≤ q) :
    NoPower k q := by
  rcases le_or_gt k 34 with h|h
  · intro a d ha hd hc y; exact high_power ha hd hc hk h hq y
  · exact prime_range (by omega) (by omega) (by omega)

def exponents : Finset ℕ := {5,7,11,13,17,19,23,29,31,37,41,43,47}

def remaining : Finset (ℕ × ℕ) :=
  ((Icc 5 109) ×ˢ {2}) ∪ ((Icc 4 38) ×ˢ {3}) ∪ ((Icc 4 34) ×ˢ exponents)

theorem remaining_size : remaining.card = 543 := by decide +kernel

lemma classification (q : ℕ) (p : q.Prime) (h : q < 53) :
    q = 2 ∨ q = 3 ∨ q ∈ exponents := by
  have e : ∀ i : Fin 53, i.val.Prime → i.val = 2 ∨ i.val = 3 ∨ i.val ∈ exponents :=
    by decide +kernel
  exact e ⟨q,h⟩ p

def Residual : Prop := ∀ z ∈ remaining, NoPower z.1 z.2

theorem prime_or_small (k q : ℕ) (hk : 4 ≤ k) (p : q.Prime) :
    (k,q) ∈ remaining ∨ NoPower k q := by
  by_cases hq : 53 ≤ q
  · exact .inr (all_high hk hq)
  rcases classification q p (by omega) with eq|eq|e
  · subst q
    by_cases l : 110 ≤ k
    · exact .inr (prime_range (by omega) (by omega) (by omega))
    by_cases m : k = 4
    · subst k
      right
      intro a d ha hd _ y
      exact four_square ha hd y
    left
    simp only [remaining,mem_union,mem_product,mem_Icc,mem_singleton]
    exact .inl (.inl ⟨by omega,trivial⟩)
  · subst q
    by_cases l : 39 ≤ k
    · exact .inr (prime_range (by omega) (by omega) (by omega))
    left
    simp only [remaining,mem_union,mem_product,mem_Icc,mem_singleton]
    exact .inl (.inr ⟨by omega,trivial⟩)
  · have q5 : 5 ≤ q := by simp [exponents] at e; omega
    by_cases l : 35 ≤ k
    · exact .inr (prime_range l (by omega) (by omega))
    left
    simp only [remaining,mem_union,mem_product,mem_Icc,mem_singleton]
    exact .inr ⟨by omega,e⟩

theorem from_remaining (hr : Residual) {k l : ℕ} (hk : 4 ≤ k) (hl : 2 ≤ l) :
    NoPower k l := by
  obtain ⟨q,hp,hd⟩ := Nat.exists_prime_and_dvd (show l ≠ 1 by omega)
  apply of_dvd hd
  exact (prime_or_small k q hk hp).elim (hr (k,q)) id

theorem finset_of_remaining (hr : Residual) :
    True ↔ ∀ k l : ℕ, l > 1 → k ≥ 4 → FinsetForm k l :=
  ⟨fun _ _ _ hl hk => (from_remaining hr hk hl).toFinset,fun _ => trivial⟩

end Next672

#print axioms Next672.remaining_size
#print axioms Next672.all_high
#print axioms Next672.finset_of_remaining
