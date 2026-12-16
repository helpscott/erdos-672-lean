import Next672.OctWalk
import Next672.Patterns
import Step672.Statement
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Next672.Oct
variable {n q : ℕ} {ps old fresh : List ℕ} {A B : List (ℕ → ℕ)}

def Reached (n q : ℕ) (ps : List ℕ) (A : List (ℕ → ℕ)) : Prop :=
  ∀ P : AP, P.n=n → P.IsPower q → Extends n q ps P.peak A

def centers (n q : ℕ) : List ℕ :=
  if q=2 then [0,n,n+1] else List.range (n+2)

def seeds (n q : ℕ) := (centers n q).map fun t => fun _ : ℕ => t

def Complete (n : ℕ) (ps : List ℕ) : Prop :=
  ∀ p : Fin (n+1), Nat.Prime p.val → p.val ∈ ps
instance (n : ℕ) (ps : List ℕ) : Decidable (Complete n ps) := by
  unfold Complete;infer_instance

def Classified (n q : ℕ) : Prop :=
  ∀ P : AP, P.n=n → P.IsPower q → ∃ t ∈ centers n q, P.Pattern q t

def Pass (n q : ℕ) (old fresh : List ℕ) (A B : List (ℕ → ℕ)) (K : Key) : Prop :=
  K.Valid n q ∧ K.Padded n q ∧ K.Covers n q (old++fresh) ∧ K.stage n q old fresh A B=true

instance (n q : ℕ) (old fresh : List ℕ) (A B : List (ℕ → ℕ)) (K : Key) :
    Decidable (Pass n q old fresh A B K) := by unfold Pass;infer_instance

theorem start (n q : ℕ) : Reached n q [] [fun _ => 0] := by
  intro P _ _
  simp [Extends,sig]

theorem extend [NeZero q] (fit : FitsRows n q) (re : Reached n q old A) (fresh : List ℕ)
    (B : List (ℕ → ℕ)) (K : Key) (pass : Pass n q old fresh A B K) :
    Reached n q (fresh.reverse++old) B := by
  intro P e hw
  subst n
  exact Key.stage_true fit pass.1 pass.2.1 pass.2.2.1 pass.2.2.2 hw (re P rfl hw)

lemma entry {p : ℕ} {f g : ℕ → ℕ} (h : sig n q ps f = sig n q ps g) (a : p ∈ ps) :
    word n q p (f p) = word n q p (g p) := by
  induction ps with
  | nil => simp at a
  | cons r rs ih =>
    have e := List.cons.inj (show word n q r (f r)::sig n q rs f = word n q r (g r)::sig n q rs g from h)
    rcases List.mem_cons.mp a with rfl|l
    · exact e.1
    · exact ih e.2 l

theorem finish [NeZero q] (fit : FitsRows n q) (re : Reached n q ps (seeds n q))
    (all : Complete n ps) : Classified n q := by
  intro P e hw
  subst n
  obtain ⟨f,hf,eq⟩ := List.mem_map.mp (re P rfl hw)
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hf
  refine ⟨t,ht,fun p pr l => ?_⟩
  have a : p ∈ ps := all ⟨p,Nat.lt_succ_of_le l⟩ pr
  have m : word P.n q p t = word P.n q p (P.peak p) :=
    entry eq a
  exact (word_iff fit.2.1 pr fit.1).mp m.symm

theorem Classified.square (cl : Classified n 2) (hn : 12≤n) : Step672.NoPower (n+1) 2 := by
  intro a d ha hd hc y e
  let P : AP := ⟨a,d,n,ha,hd,by omega,hc⟩
  have hw : P.IsPower 2 := ⟨y,e⟩
  obtain ⟨t,l,h⟩ := cl P rfl hw
  apply P.square_endpoints hw hn
  simp [centers] at l
  rcases l with rfl|rfl|rfl
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr h)
end Next672.Oct
#print axioms Next672.Oct.extend
#print axioms Next672.Oct.finish
#print axioms Next672.Oct.Classified.square
