import Next672.KDisc
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 10000
namespace Next672.K6
open NumberField Module
open scoped NumberField nonZeroDivisors
open InfinitePlace
open scoped Real

abbrev O := 𝓞 M
def inc := algebraMap O M
lemma inc_inj : Function.Injective inc := IsFractionRing.injective _ _
lemma int_inc (x : O) : IsIntegral ℤ (inc x) := x.2

theorem discCast (V : Fin 6 → O) :
    (algebraMap ℤ ℚ) (Algebra.discr ℤ V)=Algebra.discr ℚ (fun i => inc (V i)) := by
  rw [Algebra.discr_def,Algebra.discr_def,RingHom.map_det,RingHom.mapMatrix_apply]
  congr 1
  ext i j
  rw [Matrix.map_apply,Algebra.traceMatrix_apply,Algebra.traceMatrix_apply,
    Algebra.traceForm_apply,Algebra.traceForm_apply,←map_mul]
  exact (Algebra.trace_localization ℤ (Rₘ:=ℚ) (Sₘ:=M) ℤ⁰ _).symm

theorem discDvd (V : Fin 6 → O) : discr M ∣ Algebra.discr ℤ V := by
  classical
  let b : Basis (Fin 6) ℤ O := (RingOfIntegers.basis M).reindex (Fintype.equivOfCardEq (by
    rw [←Module.finrank_eq_card_basis (RingOfIntegers.basis M),RingOfIntegers.rank,dim,Fintype.card_fin]))
  have e := Algebra.discr_of_matrix_vecMul (⇑b) (b.toMatrix V)
  rw [Basis.toMatrix_map_vecMul,discr_eq_discr] at e
  exact ⟨_,e.trans (mul_comm ..)⟩

theorem discLe : |(discr M:ℝ)| ≤ 177147 := by
  let V : Fin 6 → O := fun i => ⟨B i,integersB i⟩
  have e : (fun i => inc (V i))=B := rfl
  have z := discCast V
  rw [e] at z
  have u := discrB
  rw [←z,algebraMap_int_eq,Int.coe_castRingHom] at u
  change |(↑(Algebra.discr ℤ V):ℚ)| = 177147 at u
  have h : |Algebra.discr ℤ V| = 177147 := by exact_mod_cast u
  have v : (Algebra.discr ℤ V) ≠ 0 := by intro t;rw [t] at h;norm_num at h
  have l := Int.natAbs_le_of_dvd_ne_zero (discDvd V) v
  have j : |discr M| ≤ |Algebra.discr ℤ V| := by
    simpa only [Int.natCast_natAbs] using (Int.ofNat_le.mpr l)
  rw [h] at j
  exact_mod_cast j

theorem minkowski :
    (4 / π) ^ nrComplexPlaces M *
      ((finrank ℚ M).factorial / (finrank ℚ M) ^ (finrank ℚ M) * √|(discr M:ℝ)|) < (16:ℝ) := by
  rw [places,dim]
  have u : (4:ℝ)/π≤4/3 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) Real.pi_gt_three.le
  have v : √|(discr M:ℝ)|≤421 := by
    rw [Real.sqrt_le_iff]
    exact ⟨by norm_num,discLe.trans (by norm_num)⟩
  calc
    _ ≤ ((4:ℝ)/3)^3 * (↑(Nat.factorial 6) / (6:ℝ)^6 * 421) := by
      push_cast
      gcongr
    _ < _ := by norm_num [Nat.factorial]
end Next672.K6
#print axioms Next672.K6.minkowski
