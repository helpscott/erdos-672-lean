import Step672.LargePrime

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Step672
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Spectral OAI.NumberTheory.Beal.Weighted
open OAI.NumberTheory.Transcendence.Arith NumberField Real
open scoped Matrix BigOperators

open Finset

/-- Natural-number version, written with the product over 0,...,k-1. -/
def NoPower (k l : ℕ) : Prop :=
  ∀ a d : ℕ, 0 < a → 0 < d → a.Coprime d →
    ∀ y : ℕ, (∏ i ∈ range k, (a+i*d)) ≠ y^l

theorem prime_range {k q : ℕ} (hk : 35 ≤ k) (hq : 2 ≤ q)
    (h : (q = 2 ∧ 110 ≤ k) ∨ (q = 3 ∧ 39 ≤ k) ∨ 5 ≤ q) : NoPower k q := by
  intro a d ha hd hc y hy
  let P : AP := ⟨a,d,k-1,ha,hd,by omega,hc⟩
  apply P.no_power hq (by change (q = 2 ∧ 109 ≤ k-1) ∨ (q = 3 ∧ 38 ≤ k-1) ∨ 5 ≤ q;omega)
  exact ⟨y,by simpa [P,AP.total,AP.term,Nat.sub_add_cancel (show 1 ≤ k by omega)] using hy⟩

theorem of_dvd {k l q : ℕ} (hq : q ∣ l) (hs : NoPower k q) : NoPower k l := by
  obtain ⟨m,rfl⟩ := hq
  intro a d ha hd hc y
  rw [pow_mul']
  exact hs a d ha hd hc _

/-- Main unconditional theorem with no bound on a, d, l or k. -/
theorem long_progressions {a d k l : ℕ} (ha : 0 < a) (hd : 0 < d) (hc : a.Coprime d)
    (hk : 110 ≤ k) (hl : 2 ≤ l) (y : ℕ) :
    (∏ i ∈ range k, (a+i*d)) ≠ y^l := by
  obtain ⟨q,hq,hql⟩ := Nat.exists_prime_and_dvd (show l ≠ 1 by omega)
  have hh := hq.eq_two_or_odd
  exact of_dvd hql (prime_range (by omega) hq.two_le (by have := hq.two_le; omega)) a d ha hd hc y

/-- Three short ranges, still supplied from the literature in the written proof.
The first range includes unbounded prime exponents. -/
structure ShortRanges : Prop where
  short : ∀ k q : ℕ, 4 ≤ k → k ≤ 34 → q.Prime → NoPower k q
  square : ∀ k : ℕ, 35 ≤ k → k ≤ 109 → NoPower k 2
  cube : ∀ k : ℕ, 35 ≤ k → k ≤ 38 → NoPower k 3

theorem complete_of_short (s : ShortRanges) {k l : ℕ} (hk : 4 ≤ k) (hl : 2 ≤ l) :
    NoPower k l := by
  obtain ⟨q,hq,hql⟩ := Nat.exists_prime_and_dvd (show l ≠ 1 by omega)
  apply of_dvd hql
  by_cases h0 : k ≤ 34
  · exact s.short k q hk h0 hq
  by_cases h2 : q = 2 ∧ k ≤ 109
  · rw [h2.1]; exact s.square k (by omega) h2.2
  by_cases h3 : q = 3 ∧ k ≤ 38
  · rw [h3.1]; exact s.cube k (by omega) h3.2
  have := hq.eq_two_or_odd
  have := hq.two_le
  exact prime_range (by omega) hq.two_le (by omega)

/-- Explicit interface to the four references used for the short ranges.
No axiom or proof placeholder is introduced here. -/
structure Published : Prop where
  ghp : ∀ k q : ℕ, 4 ≤ k → k ≤ 34 → q.Prime → NoPower k q
  htt : ∀ k : ℕ, 35 ≤ k → k ≤ 38 → NoPower k 3
  consecutive : ∀ k a : ℕ, 35 ≤ k → k ≤ 109 → 0 < a →
    ∀ y : ℕ, (∏ i ∈ range k, (a+i*1)) ≠ y^2
  hlst : ∀ k a d : ℕ, 4 ≤ k → k ≤ 109 → 2 ≤ a → 2 ≤ d → a.Coprime d →
    ∀ y : ℕ, (∏ i ∈ range k, (a+i*d)) ≠ y^2

theorem Published.toShort (s : Published) : ShortRanges := by
  refine ⟨s.ghp,?_,s.htt⟩
  intro k hk hu a d ha hd hc y
  by_cases h1 : d = 1
  · subst d; exact s.consecutive k a hk hu ha y
  by_cases ha1 : a = 1
  · have hc' := Nat.coprime_add_self_left.mpr hc
    have hh := s.hlst (k-1) (a+d) d (by omega) (by omega) (by omega) (by omega) hc' y
    have he : (∏ i ∈ range k, (a+i*d)) = ∏ i ∈ range (k-1), (a+d+i*d) := by
      conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ k by omega), prod_range_succ']
      simp only [zero_mul,add_zero,ha1,mul_one]
      apply prod_congr rfl; intro i _; ring
    rw [he]
    exact hh
  exact s.hlst k a d (by omega) hu (by omega) (by omega) hc y

end Step672
