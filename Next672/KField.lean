import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 10000
namespace Next672.K6
open NumberField Module
open scoped NumberField nonZeroDivisors

open Polynomial
def poly : ℚ[X] := X^6-C (-3)

instance polynomial_irred : Fact (Irreducible poly) := by
  have h := monic_X_pow_sub_C (-3:ℤ) (by decide : 6≠0)
  have e := degree_X_pow_sub_C (by decide : 0<6) (-3:ℤ)
  have g : Irreducible ((X:ℤ[X])^6-C (-3)) := by
    apply Polynomial.irreducible_of_eisenstein_criterion
      ((Ideal.span_singleton_prime (by decide : (3:ℤ)≠0)).mpr Int.prime_three) _ _ _ _ h.isPrimitive
    · rw [h.leadingCoeff,Ideal.mem_span_singleton];decide
    · intro n hn
      rw [e,Nat.cast_lt] at hn
      rw [Ideal.mem_span_singleton,coeff_sub,coeff_X_pow,ite_eq_right hn.ne,coeff_C]
      split <;> decide
    · rw [e];norm_num
    · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton,coeff_sub,coeff_X_pow,coeff_C]
      decide
  constructor
  simpa [poly,map_ofNat] using (IsPrimitive.Int.irreducible_iff_irreducible_map_cast h.isPrimitive).mp g

abbrev M := AdjoinRoot poly
instance nf : NumberField M := by
  let _ := (AdjoinRoot.powerBasis polynomial_irred.out.ne_zero).finite
  exact NumberField.mk

theorem dim : finrank ℚ M=6 := by
  rw [(AdjoinRoot.powerBasis polynomial_irred.out.ne_zero).finrank,AdjoinRoot.powerBasis_dim]
  exact natDegree_X_pow_sub_C

def ρ : M := AdjoinRoot.root poly
def θ : M := -ρ^2
def w : M := ρ^3
def ζ : M := (w-1)/2
def ε : M := ζ+θ+ρ
def f : M := θ^2-2
def p₀ : M := θ-1
def π₁ : M := 1+ζ+ρ
def π₂ : M := -ζ-ρ

lemma eval_poly {F : Type} [Field F] (i : ℚ →+* F) (x : F) :
    eval₂ i x poly=x^6-(-3) := by
  unfold poly
  rw [eval₂_sub,eval₂_pow,eval₂_X,eval₂_C,map_neg,map_ofNat]

theorem ρ6 : ρ^6 = -3 := by
  have h : eval₂ (AdjoinRoot.of poly) ρ poly = 0 := AdjoinRoot.eval₂_root poly
  rw [eval_poly (F:=M)] at h
  exact sub_eq_zero.mp h

theorem ρne : ρ≠0 := by intro e;have h:=ρ6;rw [e] at h;norm_num at h
theorem θ3 : θ^3=3 := by unfold θ; linear_combination -ρ6
theorem θne : θ≠0 := neg_ne_zero.mpr (pow_ne_zero _ ρne)
theorem w2 : w^2= -3 := by rw [w,←pow_mul];exact ρ6
theorem wne : w≠0 := pow_ne_zero _ ρne
theorem ζ2 : ζ^2+ζ+1=0 := by unfold ζ;linear_combination w2/4
theorem ζ3 : ζ^3=1 := by linear_combination (ζ-1)*ζ2

lemma eval_minus {F : Type} [Field F] (h : ℚ →+* F) (x : F) (e : x^6= -3) :
    eval₂ h (-x) poly=0 := by
  rw [eval_poly]
  linear_combination e

def bar : M →ₐ[ℚ] M :=
  AdjoinRoot.liftAlgHom poly (Algebra.ofId ℚ M) (-ρ) (eval_minus _ _ ρ6)

@[simp] theorem barρ : bar ρ= -ρ := AdjoinRoot.liftAlgHom_root .. 
@[simp] theorem barθ : bar θ=θ := by simp [θ]
@[simp] theorem barw : bar w= -w := by simp [w];ring
@[simp] theorem barζ : bar ζ= -1-ζ := by simp [ζ,map_ofNat];ring
@[simp] theorem barf : bar f=f := by simp [f,map_ofNat]
@[simp] theorem barp₀ : bar p₀=p₀ := by simp [p₀]
@[simp] theorem barπ₁ : bar π₁=π₂ := by simp [π₁,π₂];ring
@[simp] theorem barπ₂ : bar π₂=π₁ := by simp [π₁,π₂];ring

@[simp] theorem invol (x : M) : bar (bar x)=x := by
  have h : bar.comp bar = AlgHom.id ℚ M := by
    apply AdjoinRoot.algHom_ext
    change bar (bar ρ)=ρ
    simp
  exact DFunLike.congr_fun h x

theorem norm_eps : ε*bar ε=1 := by
  simp only [ε,barζ,barθ,barρ,map_add]
  unfold ζ w θ
  linear_combination -ρ6/4
theorem norm_f : f*(4+3*θ+2*θ^2)=1 := by
  unfold f
  linear_combination (2*θ+3)*θ3
theorem two : p₀*π₁*π₂=2*f := by
  unfold p₀ π₁ π₂ ζ w f θ
  linear_combination (ρ^2/4 + 5/4)*ρ6

theorem intρ : IsIntegral ℤ ρ :=
  IsIntegral.of_pow (by decide : 0<6) (by rw [ρ6];simpa using (isIntegral_natCast (R:=ℤ) (B:=M) 3).neg)
theorem intθ : IsIntegral ℤ θ := (intρ.pow _).neg
theorem intζ : IsIntegral ℤ ζ :=
  IsIntegral.of_pow (by decide : 0<3) (by rw [ζ3];exact isIntegral_one)
theorem intε : IsIntegral ℤ ε := (intζ.add intθ).add intρ
theorem intf : IsIntegral ℤ f := (intθ.pow _).sub (by simpa using (isIntegral_natCast (R:=ℤ) (B:=M) 2))
theorem intp₀ : IsIntegral ℤ p₀ := intθ.sub isIntegral_one
theorem intπ₁ : IsIntegral ℤ π₁ := (isIntegral_one.add intζ).add intρ
theorem intπ₂ : IsIntegral ℤ π₂ := intζ.neg.sub intρ
end Next672.K6
#print axioms Next672.K6.dim
#print axioms Next672.K6.two
