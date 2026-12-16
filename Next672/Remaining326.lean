import Next672.Remaining335
import Next672.TinyLower
import Next672.TinyUpper

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 12000
namespace Next672
open Step672 (NoPower FinsetForm)
open Finset

theorem any_from_23 {k q : ℕ} (hk : 4 ≤ k) (hq : 23 ≤ q) : NoPower k q := by
  rcases le_or_gt 10 k with h|h
  · exact from_23 h hq
  intro a d ha hd hc y e
  let P : AP := ⟨a,d,k-1,ha,hd,by omega,hc⟩
  have hp : P.IsPower q :=
    ⟨y,by simpa [AP.total,AP.term,P,Nat.sub_add_cancel (show 1 ≤ k by omega)] using e⟩
  rcases le_or_gt P.n 4 with s|s
  · exact P.tiny_lower hq s hp
  · exact P.tiny_upper hq (by omega) (by dsimp [P];omega) hp

def pairs326 : Finset (ℕ × ℕ) := remaining.filter fun p => p.2 < 23

theorem pairs326_size : pairs326.card = 326 := by decide +kernel

def Remaining326 : Prop := ∀ z ∈ pairs326, NoPower z.1 z.2

theorem ranges326 : pairs326 =
    ((Icc 5 109) ×ˢ {2}) ∪ ((Icc 4 38) ×ˢ {3}) ∪ ((Icc 4 34) ×ˢ {5,7,11,13,17,19}) := by
  ext z
  simp only [pairs326,mem_filter,remaining,mem_union,mem_product,mem_Icc,
    mem_insert,mem_singleton,exponents]
  omega

theorem all_of_326 (hr : Remaining326) {k l : ℕ} (hk : 4 ≤ k) (hl : 2 ≤ l) :
    NoPower k l := by
  apply from_remaining _ hk hl
  intro z hz
  rcases lt_or_ge z.2 23 with m|m
  · exact hr z (mem_filter.mpr ⟨hz,m⟩)
  · have four : 4 ≤ z.1 := by
      simp only [remaining,mem_union,mem_product,mem_Icc,mem_singleton] at hz
      omega
    exact any_from_23 four m

theorem finset_of_326 (hr : Remaining326) :
    True ↔ ∀ k l : ℕ, l > 1 → k ≥ 4 → FinsetForm k l :=
  ⟨fun _ _ _ hl hk => (all_of_326 hr hk hl).toFinset,fun _ => trivial⟩
end Next672
#print axioms Next672.any_from_23
#print axioms Next672.ranges326
#print axioms Next672.pairs326_size
#print axioms Next672.finset_of_326
