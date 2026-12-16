import Next672.Normal
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
namespace Next672
def PairTest (n q r m s t : ℕ) : Prop :=
  ∀ a b : Fin (n+2), Normal n r m (TwoCol n q a b) →
    Normal n s t (TwoCol n q a b) → ∃ u : Fin (n+2), MatchTwo n q a b u
instance (n q r m s t : ℕ) : Decidable (PairTest n q r m s t) := by
  unfold PairTest;infer_instance

lemma small_pair {n q : ℕ} (hn : n=3 ∨ n=4) (hq : Listed q) :
    ∃ r m s t : ℕ, r.Prime ∧ q*m=r-1 ∧ s.Prime ∧ q*t=s-1 ∧ PairTest n q r m s t := by
  rcases hn with rfl|rfl <;> rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨11,2,11,2,by decide +kernel⟩
  · exact ⟨29,4,29,4,by decide +kernel⟩
  · exact ⟨23,2,23,2,by decide +kernel⟩
  · exact ⟨53,4,53,4,by decide +kernel⟩
  · exact ⟨103,6,103,6,by decide +kernel⟩
  · exact ⟨191,10,191,10,by decide +kernel⟩
  · exact ⟨11,2,31,6,by decide +kernel⟩
  · exact ⟨29,4,29,4,by decide +kernel⟩
  · exact ⟨23,2,23,2,by decide +kernel⟩
  · exact ⟨79,6,79,6,by decide +kernel⟩
  · exact ⟨103,6,103,6,by decide +kernel⟩
  · exact ⟨191,10,191,10,by decide +kernel⟩

theorem AP.small_listed (P : AP) {q : ℕ} (hn : P.n ≤ 4) (hw : P.IsPower q)
    (hq : Listed q) : False := by
  obtain ⟨r,m,s,t,pr,er,ps,es,h⟩ :=
    small_pair (show P.n=3 ∨ P.n=4 by have := P.hn;omega) hq
  have ap : 0<q := by unfold Listed at hq;omega
  have c : basisCoef P.n q P.peak = TwoCol P.n q (P.peak 2) (P.peak 3) :=
    funext (P.two_basis hn q)
  have e₁ := P.normal hw ap pr er
  have e₂ := P.normal hw ap ps es
  rw [c] at e₁ e₂
  obtain ⟨u,hu⟩ := h ⟨_,Nat.lt_succ_of_le (P.peak_le 2)⟩
    ⟨_,Nat.lt_succ_of_le (P.peak_le 3)⟩ e₁ e₂
  exact P.listed_pattern hw (P.from_match (t:=u) hn hu) hq

theorem small_listed {k q : ℕ} (hk : k=4 ∨ k=5) (hq : Listed q) : Step672.NoPower k q := by
  intro a d ha hd hc y e
  let P : AP := ⟨a,d,k-1,ha,hd,by omega,hc⟩
  have hp : P.IsPower q :=
    ⟨y,by simpa [AP.total,AP.term,P,Nat.sub_add_cancel (show 1 ≤ k by omega)] using e⟩
  exact P.small_listed (by dsimp [P];omega) hp hq
end Next672
#print axioms Next672.small_listed
