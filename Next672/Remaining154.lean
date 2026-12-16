import Next672.TierSquare
import Next672.Remaining312
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 13000
namespace Next672
open Step672 (NoPower FinsetForm)
open Finset

def InTier (k q : ℕ) : Prop :=
    (q=2 ∧ 86≤k) ∨ (q=3 ∧ 30≤k) ∨ (5≤q ∧ 17≤k) ∨ (7≤q ∧ 15≤k) ∨
    (11≤q ∧ 14≤k) ∨ (13≤q ∧ 13≤k)

instance (k q : ℕ) : Decidable (InTier k q) := by unfold InTier;infer_instance

theorem new_range {k q : ℕ} (hk : InTier k q) : NoPower k q := by
  unfold InTier at hk
  by_cases lg : (q=2 ∧ 110≤k) ∨ (q=3 ∧ 39≤k) ∨ (5≤q ∧ 35≤k)
  · exact Step672.prime_range (by omega) (by omega) (by omega)
  intro a d ha hd hc y e
  let P : AP := ⟨a,d,k-1,ha,hd,by omega,hc⟩
  have hp : P.IsPower q :=
    ⟨y,by simpa [AP.total,AP.term,P,Nat.sub_add_cancel (show 1 ≤ k by omega)] using e⟩
  by_cases q2 : q=2
  · subst q
    exact P.tier_square hp (by dsimp [P];omega) (by dsimp [P];omega)
  exact P.tier_odd hp (by dsimp [P];omega) (by dsimp [P];omega)

theorem above_85 {k l : ℕ} (hk : 86≤k) (hl : 2≤l) : NoPower k l := by
  obtain ⟨q,hp,hd⟩ := Nat.exists_prime_and_dvd (show l ≠ 1 by omega)
  have q4 : q ≠ 4 := by rintro rfl;revert hp;decide
  exact Step672.of_dvd hd (new_range (by unfold InTier;have := hp.two_le;omega))

def pairs154 : Finset (ℕ × ℕ) :=
  pairs312.filter fun z => ¬InTier z.1 z.2

theorem pairs154_size : pairs154.card=154 := by decide +kernel
theorem ranges154 : pairs154 =
    (Icc 6 85 ×ˢ {2}) ∪ ((Icc 6 29 ∪ {4}) ×ˢ {3}) ∪ (Icc 6 16 ×ˢ {5}) ∪
    (Icc 6 14 ×ˢ {7}) ∪ (Icc 6 13 ×ˢ {11}) ∪ (Icc 6 12 ×ˢ {13,17,19}) := by
  ext ⟨k,q⟩
  simp only [pairs154,mem_filter,InTier,ranges312,mem_union,mem_product,mem_Icc,
    mem_insert,mem_singleton]
  by_cases h : q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=11 ∨ q=13 ∨ q=17 ∨ q=19
  · rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num <;> omega
  · simp only [not_or] at h
    simp [h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,
      h.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2]

def Remaining154 := ∀ z ∈ pairs154, NoPower z.1 z.2

theorem reduction154 (hr : Remaining154) : Remaining312 := by
  intro z hz
  by_cases h : InTier z.1 z.2
  · exact new_range h
  · exact hr z (mem_filter.mpr ⟨hz,h⟩)

theorem finset_of_154 (hr : Remaining154) :
    True ↔ ∀ k l : ℕ, l > 1 → k ≥ 4 → FinsetForm k l :=
  finset_of_312 (reduction154 hr)
end Next672
#print axioms Next672.new_range
#print axioms Next672.above_85
#print axioms Next672.ranges154
#print axioms Next672.pairs154_size
#print axioms Next672.finset_of_154
