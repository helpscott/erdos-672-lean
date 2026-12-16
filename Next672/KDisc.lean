import Next672.KField
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 10000
namespace Next672.K6
open NumberField Module
open scoped NumberField nonZeroDivisors
open Polynomial InfinitePlace
open scoped Matrix

instance tc : IsTotallyComplex M := by
  constructor
  intro v
  apply not_isReal_iff_isComplex.mp
  intro h
  have e := congrArg (embedding_of_isReal h) w2
  rw [map_pow,map_neg,map_ofNat] at e
  nlinarith [sq_nonneg (embedding_of_isReal h w)]

theorem places : nrComplexPlaces M=3 := by
  have h := card_add_two_mul_card_eq_rank M
  rw [dim,IsTotallyComplex.nrRealPlaces_eq_zero] at h
  omega

theorem rank : NumberField.Units.rank M=2 := by
  rw [NumberField.Units.rank,card_eq_nrRealPlaces_add_nrComplexPlaces,
    places,IsTotallyComplex.nrRealPlaces_eq_zero]

theorem pol_norm : |Algebra.norm ℚ ρ| = 3 := by
  apply (pow_left_inj₀ (abs_nonneg _) (by norm_num : (0:ℚ)≤3)
    (by decide : 6≠0)).mp
  rw [←abs_pow,←map_pow,ρ6,show (-3:M)=(algebraMap ℚ M) (-3) by norm_num,
    Algebra.norm_algebraMap,dim]
  norm_num

theorem mon : poly.Monic := monic_X_pow_sub_C _ (by decide)

def powB : PowerBasis ℚ M := AdjoinRoot.powerBasis polynomial_irred.out.ne_zero

theorem minρ : minpoly ℚ ρ=poly := by
  exact minpoly.eq_of_irreducible_of_monic polynomial_irred.out (by
    rw [aeval_def,eval_poly,ρ6,sub_self]) mon |>.symm

theorem derivative_eval : (aeval ρ (derivative poly)) = 6*ρ^5 := by
  have h (x : M) : aeval x (derivative ((X:ℚ[X])^6-C (-3))) = 6*x^5 := by
    rw [derivative_sub,derivative_pow,derivative_X,derivative_C]
    simp [map_ofNat]
  exact h _

theorem power_disc :
    |Algebra.discr ℚ (fun i : Fin 6 => ρ^(i:ℕ))| = 11337408 := by
  have d : powB.dim=6 := by rw [←powB.finrank];exact dim
  let e : Fin powB.dim ≃ Fin 6 := finCongr d
  have eq : (fun i : Fin 6 => ρ^(i:ℕ))=powB.basis ∘ e.symm := by
    funext i
    rw [Function.comp_apply,PowerBasis.basis_eq_pow];rfl
  have gen : powB.gen=ρ := AdjoinRoot.powerBasis_gen ..
  rw [eq,Algebra.discr_reindex,Algebra.discr_powerBasis_eq_norm ℚ powB,gen,minρ,derivative_eval,
    dim,map_mul,map_pow,show (6:M)=(algebraMap ℚ M) 6 by norm_num,
    Algebra.norm_algebraMap,dim,abs_mul,abs_mul,abs_pow (Algebra.norm ℚ ρ),pol_norm]
  norm_num

def B : Fin 6 → M := ![1,ρ,ρ^2,ζ,ζ*ρ,ζ*ρ^2]
def A : Matrix (Fin 6) (Fin 6) ℚ :=
  !![1,0,0,1,0,0;0,1,0,0,1,0;0,0,1,0,0,1;0,0,0,2,0,0;0,0,0,0,2,0;0,0,0,0,0,2]

theorem detA : A.det=8 := by
  have h : A.IsUpperTriangular := by
    intro i j e
    fin_cases i <;> fin_cases j <;> norm_num [A] at *
  rw [Matrix.det_of_isUpperTriangular h]
  norm_num [Fin.prod_univ_succ,A]

theorem discrB : |Algebra.discr ℚ B|=177147 := by
  have e : Matrix.vecMul B (A.map (algebraMap ℚ M)) = fun i : Fin 6 => ρ^(i:ℕ) := by
    funext i
    fin_cases i <;> norm_num [Matrix.vecMul,dotProduct,Fin.sum_univ_succ,A,B,ζ,w,map_ofNat] <;> ring
  have z := power_disc
  rw [←e,Algebra.discr_of_matrix_vecMul,detA,abs_mul] at z
  norm_num at z
  linarith

theorem integersB (i : Fin 6) : IsIntegral ℤ (B i) := by
  fin_cases i
  · exact isIntegral_one
  · exact intρ
  · exact intρ.pow _
  · exact intζ
  · exact intζ.mul intρ
  · exact intζ.mul (intρ.pow _)

end Next672.K6
#print axioms Next672.K6.discrB
#print axioms Next672.K6.places
