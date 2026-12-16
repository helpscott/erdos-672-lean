import Mathlib.Algebra.Module.ZLattice.Covolume
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Next672.C150
open MeasureTheory Module
open scoped Matrix

abbrev V := Fin 3 → ℝ
abbrev Mat := Matrix (Fin 3) (Fin 3) ℝ
theorem small_vec (M : Mat) (r : V) (hr : ∀ i, 0 < r i) (det : M.det ≠ 0)
    (sm : |M.det| < ∏ i, r i) :
    ∃ z : Fin 3 → ℤ, z ≠ 0 ∧ ∀ i, |(M *ᵥ fun j => (z j:ℝ)) i| ≤ r i := by
  let b := Pi.basisFun ℝ (Fin 3)
  let F := ZSpan.fundamentalDomain b
  let L := Submodule.span ℤ (Set.range b)
  let f := Matrix.toLin' M
  have df : LinearMap.det f=M.det := by simp [f]
  have ne : LinearMap.det f≠0 := by rwa [df]
  have fund : IsAddFundamentalDomain L.toAddSubgroup F volume :=
    ZSpan.isAddFundamentalDomain b volume
  let W : Set V := f ⁻¹' Set.Icc (-r) r
  have vol : volume W = ENNReal.ofReal (|M.det|⁻¹ * (2^3 * ∏ i, r i)) := by
    rw [show W=f ⁻¹' Set.Icc (-r) r from rfl, Measure.addHaar_preimage_linearMap _ ne,
      df,abs_inv,Real.volume_Icc_pi,ENNReal.ofReal_mul (by positivity)]
    congr 1
    simp only [Pi.neg_apply,sub_neg_eq_add,←two_mul]
    rw [←ENNReal.ofReal_prod_of_nonneg (fun i _ => mul_nonneg (by norm_num) (hr i).le),
      Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  have v : volume F * 2^finrank ℝ V < volume W := by
    have vF : volume F=1 := by
      rw [show F=ZSpan.fundamentalDomain (Pi.basisFun ℝ (Fin 3)) from rfl,
        ZSpan.fundamentalDomain_pi_basisFun,Real.volume_pi_Ico]
      simp
    rw [vol,vF,one_mul,finrank_pi,Fintype.card_fin]
    have pos := abs_pos.mpr det
    have ineq : (2:ℝ)^3 < |M.det|⁻¹ * (2^3 * ∏ i, r i) := by
      rw [←div_eq_inv_mul,lt_div_iff₀ pos]
      exact mul_lt_mul_of_pos_left sm (by norm_num)
    simpa using (ENNReal.ofReal_lt_ofReal_iff (by linarith : 0< |M.det|⁻¹ * (2^3 * ∏ i, r i))).mpr ineq
  have symm (x : V) (h : x ∈ W) : -x ∈ W := by
    change -r ≤ f (-x) ∧ f (-x) ≤ r
    rw [map_neg]
    exact ⟨neg_le_neg h.2,neg_le.mp h.1⟩
  have cv : Convex ℝ W := (convex_Icc _ _).linear_preimage f
  have repr (x : L.toAddSubgroup) : ∃ z : Fin 3 → ℤ, (fun j => (z j:ℝ)) = (x:V) := by
    have m : (x:V) ∈ Submodule.span ℤ (Set.range b) := x.property
    rw [b.mem_span_iff_repr_mem ℤ] at m
    choose z hz using m
    refine ⟨z,?_⟩
    funext j
    simpa [b] using hz j
  have : Countable L.toAddSubgroup := by
    apply Function.Injective.countable (f:=fun x => (repr x).choose)
    intro x y e
    apply Subtype.ext
    dsimp only at e
    rw [←(repr x).choose_spec,←(repr y).choose_spec,e]
  obtain ⟨x,nx,hx⟩ := exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure fund symm cv v
  obtain ⟨z,e⟩ := repr x
  refine ⟨z,?_,fun i => ?_⟩
  · intro zero
    apply nx
    apply Subtype.ext
    rw [←e,zero]
    funext j
    simp
  · rw [e,abs_le]
    exact ⟨hx.1 i,hx.2 i⟩
end Next672.C150
#print axioms Next672.C150.small_vec
