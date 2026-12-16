import Next672.ShortPairs
import Next672.FourCube
import Next672.Remaining326

set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 18000
namespace Next672
open Step672 (NoPower FinsetForm)
open Finset

theorem small_complete {k q : ℕ} (hk : k=4 ∨ k=5)
    (hp : q.Prime) (h : k=4 → q≠3) : NoPower k q := by
  rcases lt_or_ge q 23 with l|l
  · have cases : q=2 ∨ q=3 ∨ Listed q := by
      have f : ∀ j : Fin 23, j.val.Prime →
          j.val=2 ∨ j.val=3 ∨ j.val=5 ∨ j.val=7 ∨ j.val=11 ∨ j.val=13 ∨ j.val=17 ∨ j.val=19 :=
        by decide +kernel
      exact f ⟨q,l⟩ hp
    rcases cases with rfl|rfl|z
    · rcases hk with rfl|rfl
      · intro a d ha hd _ y
        exact four_square ha hd y
      · exact five_small (.inl rfl)
    · have : k=5 := by omega
      rw [this]
      exact five_small (.inr rfl)
    · exact small_listed hk z
  · exact any_from_23 (by omega) l

theorem five_complete {l : ℕ} (hl : 2≤l) : NoPower 5 l := by
  obtain ⟨q,hp,hd⟩ := Nat.exists_prime_and_dvd (show l ≠ 1 by omega)
  exact Step672.of_dvd hd (small_complete (.inr rfl) hp (by omega))

theorem four_complete (barrier : Sextic) {l : ℕ} (hl : 2≤l) : NoPower 4 l := by
  obtain ⟨q,hp,hd⟩ := Nat.exists_prime_and_dvd (show l ≠ 1 by omega)
  apply Step672.of_dvd hd
  by_cases h : q=3
  · rw [h]; exact four_of_sextic barrier
  · exact small_complete (.inl rfl) hp (fun _ => h)

def pairs312 : Finset (ℕ × ℕ) :=
  pairs326.filter fun z => 6≤z.1 ∨ z=(4,3)

theorem pairs312_size : pairs312.card=312 := by decide +kernel
theorem ranges312 : pairs312 =
    ((Icc 6 109) ×ˢ {2}) ∪ (((Icc 6 38) ∪ {4}) ×ˢ {3}) ∪
    ((Icc 6 34) ×ˢ {5,7,11,13,17,19}) := by
  ext z
  simp only [pairs312,mem_filter,ranges326,mem_union,mem_product,mem_Icc,
    mem_insert,mem_singleton,Prod.ext_iff]
  omega

def Remaining312 := ∀ z ∈ pairs312, NoPower z.1 z.2

theorem reduction312 (hr : Remaining312) : Remaining326 := by
  intro z hz
  by_cases h : 6≤z.1 ∨ z=(4,3)
  · exact hr z (mem_filter.mpr ⟨hz,h⟩)
  simp only [ranges326,mem_union,mem_product,mem_Icc,mem_insert,mem_singleton] at hz
  have pr : z.2.Prime := by
    have v : z.2=2 ∨ z.2=3 ∨ Listed z.2 := by unfold Listed;omega
    rcases v with e|e|(e|e|e|e|e|e) <;> rw [e] <;> decide
  apply small_complete (by omega) pr
  intro e f
  exact h (.inr (Prod.ext e f))

theorem finset_of_312 (hr : Remaining312) :
    True ↔ ∀ k l : ℕ, l > 1 → k ≥ 4 → FinsetForm k l :=
  finset_of_326 (reduction312 hr)
end Next672
#print axioms Next672.small_complete
#print axioms Next672.ranges312
#print axioms Next672.pairs312_size
#print axioms Next672.finset_of_312
#print axioms Next672.five_complete
#print axioms Next672.four_complete
