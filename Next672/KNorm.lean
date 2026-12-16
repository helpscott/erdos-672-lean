import Next672.KBound
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 10000
namespace Next672.K6
open NumberField Module
open scoped NumberField nonZeroDivisors
open Polynomial
def rot : M →ₐ[ℚ] M :=
  AdjoinRoot.liftAlgHom poly (Algebra.ofId ℚ M) (ζ*ρ) (by
    rw [eval_poly,mul_pow,ρ6,show ζ^6=1 by rw [show 6=3*2 from rfl,pow_mul,ζ3,one_pow]]
    ring)
@[simp] theorem rotρ : rot ρ=ζ*ρ := AdjoinRoot.liftAlgHom_root ..
@[simp] theorem rotζ : rot ζ=ζ := by
  unfold ζ w
  rw [map_div₀,map_sub,map_one,map_ofNat,map_pow,rotρ,mul_pow,ζ3,one_mul]
@[simp] theorem rotθ : rot θ=ζ^2*θ := by
  unfold θ;rw [map_neg,map_pow,rotρ,mul_pow];ring

theorem nm_map (σ : M →ₐ[ℚ] M) (x : M) :
    Algebra.norm ℚ (σ x)= Algebra.norm ℚ x :=
  Algebra.norm_eq_of_algEquiv (AlgEquiv.ofBijective σ σ.bijective) x

theorem orbit (x : M) : Algebra.norm ℚ (x*rot x*rot (rot x))=(Algebra.norm ℚ x)^3 := by
  rw [map_mul,map_mul,nm_map,nm_map,nm_map];ring

theorem cycle (x b : M) :
    (x-b)*(ζ^2*x-b)*(ζ*x-b)=x^3-b^3 := by
  rw [show ζ^2= -1-ζ by linear_combination ζ2]
  linear_combination -(x-b)*x^2 * ζ2

lemma rotrot : rot (rot θ)=ζ*θ := by
  rw [rotθ,map_mul,map_pow,rotζ,rotθ,show ζ^2*(ζ^2*θ)=ζ^3*(ζ*θ) by ring,ζ3,one_mul]

lemma orbit_p : p₀*rot p₀*rot (rot p₀)=2 := by
  unfold p₀
  rw [map_sub,map_one,map_sub,map_one,rotrot,rotθ,cycle,θ3]
  ring

lemma orbit_f : f*rot f*rot (rot f)=1 := by
  unfold f
  rw [map_sub,map_ofNat,map_sub,map_ofNat,map_pow,map_pow,rotrot,rotθ,
    mul_pow,mul_pow,show (ζ^2)^2=ζ by rw [show (ζ^2)^2=ζ^3*ζ by ring,ζ3,one_mul]]
  rw [mul_right_comm,cycle,show (θ^2)^3=(θ^3)^2 by ring,θ3]
  ring

theorem np₀ : Algebra.norm ℚ p₀=4 := by
  have h := orbit p₀
  rw [orbit_p,show (2:M)=algebraMap ℚ M 2 by norm_num,Algebra.norm_algebraMap,dim] at h
  exact (Odd.strictMono_pow (by decide : Odd 3)).injective (h.symm.trans (by norm_num : (2:ℚ)^6=4^3))

theorem nf₁ : Algebra.norm ℚ f=1 := by
  have h := orbit f
  rw [orbit_f,map_one] at h
  exact (Odd.strictMono_pow (by decide : Odd 3)).injective (h.symm.trans (one_pow 3).symm)

theorem nπ₂ : Algebra.norm ℚ π₂=Algebra.norm ℚ π₁ := by
  rw [←barπ₁,nm_map]

theorem nπ₁ : |Algebra.norm ℚ π₁|=4 := by
  have e := congrArg (Algebra.norm ℚ) two
  rw [map_mul,map_mul,map_mul,nπ₂,np₀,nf₁,show (2:M)=algebraMap ℚ M 2 by norm_num,
    Algebra.norm_algebraMap,dim] at e
  apply (pow_left_inj₀ (abs_nonneg _) (by norm_num : (0:ℚ)≤4) (by decide : 2≠0)).mp
  rw [sq_abs];linarith

def L : O := ⟨ρ,intρ⟩
def Z : O := ⟨ζ,intζ⟩
def G : O := ⟨θ,intθ⟩
def p : O := ⟨p₀,intp₀⟩
def q : O := ⟨π₁,intπ₁⟩
def r : O := ⟨π₂,intπ₂⟩
def E : O := ⟨ε,intε⟩
def F : O := ⟨f,intf⟩

@[simp] theorem iL : inc L=ρ := rfl
@[simp] theorem iZ : inc Z=ζ := rfl
@[simp] theorem iG : inc G=θ := rfl
@[simp] theorem ip : inc p=p₀ := rfl
@[simp] theorem iq : inc q=π₁ := rfl
@[simp] theorem ir : inc r=π₂ := rfl
@[simp] theorem iE : inc E=ε := rfl
@[simp] theorem iF : inc F=f := rfl
def sp (x : O) := Ideal.span ({x} : Set O)

theorem nsp (x : O) {n : ℕ} (e : |Algebra.norm ℚ (inc x)|=(n:ℚ)) :
    Ideal.absNorm (sp x) = n := by
  have h : Algebra.norm ℚ (inc x) = ↑(Algebra.norm ℤ x) :=
    Algebra.norm_localization ℤ (Rₘ:=ℚ) (Sₘ:=M) ℤ⁰ x
  rw [h] at e
  rw [sp,Ideal.absNorm_span_singleton]
  have : |Algebra.norm ℤ x| = (n:ℤ) := by exact_mod_cast e
  apply Int.ofNat_inj.mp
  rwa [Int.natCast_natAbs]

theorem nL : Ideal.absNorm (sp L)=3 := nsp _ (by rw [iL,pol_norm];rfl)
theorem np : Ideal.absNorm (sp p)=4 := nsp _ (by rw [ip,np₀];norm_num)
theorem nq : Ideal.absNorm (sp q)=4 := nsp _ (by rw [iq,nπ₁];rfl)
theorem nr : Ideal.absNorm (sp r)=4 := nsp _ (by rw [ir,nπ₂,nπ₁];rfl)

end Next672.K6
#print axioms Next672.K6.np
#print axioms Next672.K6.nq
