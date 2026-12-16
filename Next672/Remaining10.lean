import Next672.Remaining154
import Next672.OctResults
import Next672.Rows2K44To45
import Next672.Rows2K46To47
import Next672.Rows2K48To49
import Next672.Rows2K50To51
import Next672.Rows2K52To53
import Next672.Rows2K54To55
import Next672.Rows2K56To56
import Next672.Rows2K57To57
import Next672.Rows2K58To58
import Next672.Rows2K59To59
import Next672.Rows2K60To60
import Next672.Rows2K61To61
import Next672.Rows2K62To62
import Next672.Rows2K63To63
import Next672.Rows2K64To64
import Next672.Rows2K65To65
import Next672.Rows2K66To66
import Next672.Rows2K67To67
import Next672.Rows2K68To68
import Next672.Rows2K69To69
import Next672.Rows2K70To70
import Next672.Rows2K71To71
import Next672.Rows2K72To72
import Next672.Rows2K73To73
import Next672.Rows2K74To74
import Next672.Rows2K75To75
import Next672.Rows2K76To76
import Next672.Rows2K77To77
import Next672.Rows2K78To78
import Next672.Rows2K79To79
import Next672.Rows2K80To80
import Next672.Rows2K81To81
import Next672.Rows2K82To82
import Next672.Rows2K83To83
import Next672.Rows2K84To84
import Next672.Rows2K85To85
set_option autoImplicit false
set_option maxHeartbeats 6800000
set_option maxRecDepth 25000
namespace Next672
open Step672 (NoPower FinsetForm)
open Finset Oct
variable {k q : ℕ}

theorem square_class (lo : 10 ≤ k) (hi : k ≤ 85) : Classified (k-1) 2 := by
  by_cases h : k≤43
  · exact small_square_class lo h
  have hx : 44 ≤ k := by omega
  interval_cases k
  · exact class_2_44
  · exact class_2_45
  · exact class_2_46
  · exact class_2_47
  · exact class_2_48
  · exact class_2_49
  · exact class_2_50
  · exact class_2_51
  · exact class_2_52
  · exact class_2_53
  · exact class_2_54
  · exact class_2_55
  · exact class_2_56
  · exact class_2_57
  · exact class_2_58
  · exact class_2_59
  · exact class_2_60
  · exact class_2_61
  · exact class_2_62
  · exact class_2_63
  · exact class_2_64
  · exact class_2_65
  · exact class_2_66
  · exact class_2_67
  · exact class_2_68
  · exact class_2_69
  · exact class_2_70
  · exact class_2_71
  · exact class_2_72
  · exact class_2_73
  · exact class_2_74
  · exact class_2_75
  · exact class_2_76
  · exact class_2_77
  · exact class_2_78
  · exact class_2_79
  · exact class_2_80
  · exact class_2_81
  · exact class_2_82
  · exact class_2_83
  · exact class_2_84
  · exact class_2_85

theorem square_from_13 (lo : 13 ≤ k) : NoPower k 2 := by
  by_cases u : 86 ≤ k
  · exact above_85 u (by decide)
  have e := (square_class (by omega : 10≤k) (by omega)).square (by omega)
  rwa [Nat.sub_add_cancel (by omega : 1≤k)] at e

theorem cube_from_8 (lo : 8≤ k) : NoPower k 3 := by
  by_cases u : 30 ≤ k
  · exact new_range (by unfold InTier;omega)
  exact medium_cube lo (by omega)

theorem all_large_prime (hk : 4≤k) (hp : q.Prime) (lo : 5≤q) : NoPower k q := by
  by_cases short : k≤5
  · exact small_complete (by omega) hp (by omega)
  by_cases huge : 23≤q
  · exact any_from_23 hk huge
  by_cases tier : InTier k q
  · exact new_range tier
  have h : Listed q := by
    have f : ∀ i : Fin 23, i.val.Prime → 5 ≤ i.val →
        i.val=5 ∨ i.val=7 ∨ i.val=11 ∨ i.val=13 ∨ i.val=17 ∨ i.val=19 := by decide +kernel
    exact f ⟨q,by omega⟩ hp lo
  apply listed_complete (by omega)
  unfold InTier at tier
  unfold Listed at h
  omega

theorem all_from_13 {l : ℕ} (hk : 13≤k) (hl : 2≤l) : NoPower k l := by
  obtain ⟨q,hp,d⟩ := Nat.exists_prime_and_dvd (show l ≠ 1 by omega)
  apply Step672.of_dvd d
  by_cases q2 : q=2
  · rw [q2];exact square_from_13 hk
  by_cases q3 : q=3
  · rw [q3];exact cube_from_8 (by omega)
  have q4 : q≠4 := by rintro rfl;revert hp;decide
  exact all_large_prime (by omega) hp (by have := hp.two_le;omega)

def pairs10 : Finset (ℕ × ℕ) := Icc 6 12 ×ˢ {2} ∪ {4,6,7} ×ˢ {3}
theorem pairs10_size : pairs10.card=10 := by decide +kernel
def Remaining10 : Prop := ∀ z ∈ pairs10, NoPower z.1 z.2

theorem reduction10 (hr : Remaining10) : Remaining154 := by
  intro ⟨k,q⟩ hz
  simp only [ranges154,mem_product,mem_union,mem_Icc,mem_insert,mem_singleton] at hz
  by_cases sm : (k,q) ∈ pairs10
  · exact hr _ sm
  simp only [pairs10,mem_product,mem_union,mem_Icc,mem_insert,mem_singleton] at sm
  by_cases h : q=2
  · rw [h];exact square_from_13 (by omega)
  by_cases h3 : q=3
  · rw [h3];exact cube_from_8 (by omega)
  exact listed_complete (by omega) (by omega)

theorem finset_of_10 (hr : Remaining10) :
    True ↔ ∀ k l : ℕ, l > 1 → k ≥ 4 → FinsetForm k l :=
  finset_of_154 (reduction10 hr)
end Next672
#print axioms Next672.all_large_prime
#print axioms Next672.cube_from_8
#print axioms Next672.square_from_13
#print axioms Next672.all_from_13
#print axioms Next672.pairs10_size
#print axioms Next672.finset_of_10
