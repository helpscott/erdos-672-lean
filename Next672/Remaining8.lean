import Next672.Remaining10
import Next672.CDescent
set_option autoImplicit false
set_option maxHeartbeats 3800000
namespace Next672
open Step672 (NoPower FinsetForm)
open Finset
variable {k l : ℕ}

theorem cube_from_5 (lo : 5≤k) : NoPower k 3 := by
  by_cases hi : 8≤k
  · exact cube_from_8 hi
  by_cases f : k=5
  · exact f.symm ▸ five_complete (by decide : 2≤3)
  have e := (Oct.class_cube (by omega : 6≤k) (by omega)).cubic (by omega)
    (fun _ => C150.no150)
  rwa [Nat.sub_add_cancel (by omega : 1≤k)] at e

theorem all_odd_from_5 (hk : 5≤k) (hl : 2≤l) (od : Odd l) : NoPower k l := by
  obtain ⟨q,hp,d⟩ := Nat.exists_prime_and_dvd (show l ≠ 1 by omega)
  apply Step672.of_dvd d
  have q2 : q≠2 := by rintro rfl;exact od.not_two_dvd_nat d
  have q4 : q≠4 := by rintro rfl;revert hp;decide
  by_cases q3 : q=3
  · rw [q3];exact cube_from_5 hk
  exact all_large_prime (by omega) hp (by have := hp.two_le;omega)

def pairs8 : Finset (ℕ × ℕ) := insert (4,3) (Icc 6 12 ×ˢ {2})
theorem pairs8_size : pairs8.card=8 := by decide +kernel
def Remaining8 : Prop := ∀ z ∈ pairs8, NoPower z.1 z.2

theorem reduction8 (hr : Remaining8) : Remaining10 := by
  intro ⟨k,q⟩ hz
  by_cases sm : (k,q) ∈ pairs8
  · exact hr _ sm
  simp only [pairs8,pairs10,mem_product,mem_union,mem_Icc,mem_insert,mem_singleton,
    Prod.mk.injEq] at hz sm
  have hq : q=3 := by omega
  rw [hq]
  exact cube_from_5 (by omega)

theorem finset_of_8 (hr : Remaining8) :
    True ↔ ∀ k l : ℕ, l > 1 → k ≥ 4 → FinsetForm k l :=
  finset_of_10 (reduction8 hr)
end Next672
#print axioms Next672.cube_from_5
#print axioms Next672.all_odd_from_5
#print axioms Next672.pairs8_size
#print axioms Next672.finset_of_8
