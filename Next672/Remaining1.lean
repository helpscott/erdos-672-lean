import Next672.Remaining8
import Next672.SQBridge
import Next672.SQNone
import Next672.SQCases
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 20000
namespace Next672
open Step672 (NoPower FinsetForm)
open Finset Oct SQ
variable {k q l : ℕ}

theorem frames_empty {n : ℕ} (h : 5≤n) (u : n≤11) {B : ℕ → ℕ} (H : Frame n B) : False := by
  interval_cases n
  · exact H.elim no6 1 2 3 60 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · exact H.elim no7 2 4 5 120 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · exact H.elim no8 2 5 7 840 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · exact H.elim no9 2 3 5 5040 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · exact H.elim no9 2 3 5 15120 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · exact H.elim no11 2 4 7 10080 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · exact H.elim no12 4 9 11 332640 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel)

theorem short_square {n : ℕ} (h : 5≤n) (u : n≤11) : NoPower (n+1) 2 := by
  have c : Classified n 2 := by
    by_cases l : 9≤n
    · exact square_class (k:=n+1) (by omega) (by omega)
    interval_cases n
    · exact short5
    · exact short6
    · exact short7
    · exact short8
  intro a d ha hd hc y e
  let P : AP := ⟨a,d,n,ha,hd,by omega,hc⟩
  have hw : P.IsPower 2 := ⟨y,e⟩
  obtain ⟨t,ht,hp⟩ := c P rfl hw
  have f : P.Pattern 2 0 ∨ P.Pattern 2 P.n := by
    simp [centers] at ht
    rcases ht with rfl|rfl|rfl
    · exact .inl hp
    · exact .inr hp
    · exact (P.square_zero hw hp (Nat.lt_succ_self _)).elim
  obtain ⟨B,H⟩ := orient P hw f
  exact frames_empty h u H

theorem all_squares (hk : 4≤k) : NoPower k 2 := by
  by_cases hi : 13≤k
  · exact square_from_13 hi
  by_cases lo : k≤5
  · exact small_complete (by omega) Nat.prime_two (by omega)
  have z := short_square (n:=k-1) (by omega) (by omega)
  rwa [Nat.sub_add_cancel (by omega : 1≤k)] at z

theorem all_from_5 (hk : 5≤k) (hl : 2≤l) : NoPower k l := by
  rcases Nat.even_or_odd l with h|h
  · exact Step672.of_dvd (even_iff_two_dvd.mp h) (all_squares (by omega))
  · exact all_odd_from_5 hk hl h

theorem reduction1 (h : NoPower 4 3) : Remaining8 := by
  intro ⟨k,q⟩ hz
  simp [pairs8] at hz
  rcases hz with ⟨rfl,rfl⟩|⟨lo,rfl⟩
  · exact h
  · exact all_squares (by omega)

theorem finset_of_1 (h : NoPower 4 3) :
    True ↔ ∀ k l : ℕ, l > 1 → k ≥ 4 → FinsetForm k l :=
  finset_of_8 (reduction1 h)

theorem equivalent_last :
    (∀ k l : ℕ, l > 1 → k ≥ 4 → NoPower k l) ↔ NoPower 4 3 := by
  constructor
  · exact fun z => z 4 3 (by decide) (by decide)
  intro rem k l hl hk
  by_cases long : 5≤k
  · exact all_from_5 long hl
  have k4 : k=4 := by omega
  subst k
  obtain ⟨p,pr,d⟩ := Nat.exists_prime_and_dvd (show l ≠ 1 by omega)
  apply Step672.of_dvd d
  by_cases p3 : p=3
  · rwa [p3]
  exact small_complete (by omega) pr (by omega)

theorem finset_of_sextic (h : Sextic) :
    True ↔ ∀ k l : ℕ, l > 1 → k ≥ 4 → FinsetForm k l :=
  finset_of_1 (four_of_sextic h)
end Next672
#print axioms Next672.short_square
#print axioms Next672.all_squares
#print axioms Next672.all_from_5
#print axioms Next672.equivalent_last
#print axioms Next672.finset_of_1
#print axioms Next672.finset_of_sextic
