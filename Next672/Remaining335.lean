import Next672.Medium
import Next672.Residual

set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 12000
namespace Next672
open Step672 (NoPower FinsetForm)
open Finset

theorem uniform_medium {k q : ℕ} (hk : 4 ≤ k) (hq : AP.needed (k-1) ≤ q) :
    NoPower k q := by
  rcases le_or_gt k 34 with h|h
  · intro a d ha hd hc y; exact medium_power ha hd hc hk h hq y
  · unfold AP.needed at hq
    split_ifs at hq <;> exact Step672.prime_range (by omega) (by omega) (by omega)

theorem from_37 {k q : ℕ} (hk : 4 ≤ k) (hq : 37 ≤ q) : NoPower k q :=
  uniform_medium hk (by unfold AP.needed;split_ifs <;> omega)

theorem from_23 {k q : ℕ} (hk : 10 ≤ k) (hq : 23 ≤ q) : NoPower k q :=
  uniform_medium (by omega) (by unfold AP.needed;split_ifs <;> omega)

def shortList : Finset (ℕ × ℕ) :=
  remaining.filter fun p => p.2 < AP.needed (p.1-1)

theorem shortList_size : shortList.card = 335 := by decide +kernel

def Remaining335 : Prop := ∀ z ∈ shortList, NoPower z.1 z.2

theorem all_of_335 (hr : Remaining335) {k l : ℕ} (hk : 4 ≤ k) (hl : 2 ≤ l) :
    NoPower k l := by
  apply from_remaining _ hk hl
  intro z hz
  rcases lt_or_ge z.2 (AP.needed (z.1-1)) with m|m
  · exact hr z (mem_filter.mpr ⟨hz,m⟩)
  · have four : 4 ≤ z.1 := by
      simp only [remaining,mem_union,mem_product,mem_Icc,mem_singleton] at hz
      omega
    exact uniform_medium four m

theorem finset_of_335 (hr : Remaining335) :
    True ↔ ∀ k l : ℕ, l > 1 → k ≥ 4 → FinsetForm k l :=
  ⟨fun _ _ _ hl hk => (all_of_335 hr hk hl).toFinset,fun _ => trivial⟩

end Next672
#print axioms Next672.uniform_medium
#print axioms Next672.shortList_size
#print axioms Next672.finset_of_335
