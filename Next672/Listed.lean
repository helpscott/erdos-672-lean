import Next672.GapEnd
import Next672.BoundsLarge
import Next672.Five

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace Next672
variable {q : ℕ}

def Listed (q : ℕ) : Prop := q=5 ∨ q=7 ∨ q=11 ∨ q=13 ∨ q=17 ∨ q=19

lemma Listed.odd (hq : Listed q) : Odd q := by
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem Listed.bounded (hq : Listed q) : NoBounded q := by
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  · exact Gap.bounded (.inl rfl)
  · exact Gap.bounded (.inr rfl)
  · exact b11
  · exact b13
  · exact b17
  · exact b19

theorem Listed.no_triple (hq : Listed q) : NoTriple q :=
  triple_of_bounded (by unfold PrimeWindow;unfold Listed at hq;omega) hq.odd hq.bounded

theorem Listed.no_scaled (hq : Listed q) : NoScaled q :=
  scaled_of_bounded (by unfold PrimeWindow;unfold Listed at hq;omega) hq.odd hq.bounded

theorem AP.listed_pattern (P : AP) {t : ℕ} (hw : P.IsPower q) (hp : P.Pattern q t)
    (hq : Listed q) : False :=
  P.binary_end hw hp (by unfold PrimeWindow;unfold Listed at hq;omega) hq.odd hq.bounded
end Next672
#print axioms Next672.Listed.no_triple
#print axioms Next672.Listed.no_scaled
#print axioms Next672.AP.listed_pattern
