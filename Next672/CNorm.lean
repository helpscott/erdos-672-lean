import Next672.CBox
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 6000
namespace Next672.C150

def norm3 {R : Type} [CommRing R] (x y z : R) : R :=
  x^3 + 45*y^3 + 75*z^3 - 45*(x*y*z)

def Rel {R : Type} [CommRing R] (a r u v w x y z : R) : Prop :=
  a*x-15*r*z=u^2+30*v*w ∧ a*y-r*x=2*u*v+5*w^2 ∧ a*z-3*r*y=2*u*w+3*v^2

lemma norm_mul {R : Type} [CommRing R] (x y z a b c : R) :
    norm3 (x*a+15*(y*c+z*b)) (x*b+y*a+5*z*c) (x*c+z*a+3*y*b) =
      norm3 x y z * norm3 a b c := by unfold norm3;ring

lemma norm_sq {R : Type} [CommRing R] (u v w : R) :
    norm3 (u^2+30*v*w) (2*u*v+5*w^2) (2*u*w+3*v^2) = norm3 u v w ^ 2 := by
  rw [sq (norm3 u v w),←norm_mul]
  congr 1 <;> ring

lemma rel_norm {R : Type} [CommRing R] {a r u v w x y z : R} (e : Rel a r u v w x y z) :
    (a^3-45*r^3)*norm3 x y z=norm3 u v w ^ 2 := by
  rw [←norm_sq,←e.1,←e.2.1,←e.2.2]
  unfold norm3;ring

private lemma div3 {a : ℤ} (h : 3 ∣ a^3) : 3 ∣ a :=
  Int.prime_three.dvd_of_dvd_pow h

theorem norm_ne (u v w : ℤ) (nz : u≠0 ∨ v≠0 ∨ w≠0) : norm3 u v w ≠ 0 := by
  suffices h : ∀ n : ℕ, ∀ a b c : ℤ, a.natAbs+b.natAbs+c.natAbs ≤ n →
      norm3 a b c = 0 → a=0 ∧ b=0 ∧ c=0 by
    intro z
    obtain ⟨hu,hv,hw⟩ := h _ _ _ _ le_rfl z
    omega
  intro n
  induction n with
  | zero => intro a b c l _;omega
  | succ n ih =>
    intro a b c l h
    by_cases d : a=0 ∧ b=0 ∧ c=0
    · exact d
    unfold norm3 at h
    obtain ⟨i,rfl⟩ := div3 (a:=a) (by omega)
    have h1 : 9*i^3+15*b^3+25*c^3-45*(i*b*c)=0 := by linarith only [h]
    obtain ⟨k,rfl⟩ := div3 (a:=c) (by omega)
    have h2 : 3*i^3+5*b^3+225*k^3-45*(i*b*k)=0 := by linarith only [h1]
    obtain ⟨j,rfl⟩ := div3 (a:=b) (by omega)
    have z : norm3 i j k=0 := by unfold norm3;linarith only [h2]
    have := ih i j k (by omega) z
    omega


lemma norm_quot_square {a r u v w x y z C : ℤ} (nc : C≠0) (e : a^3-45*r^3=C^2)
    (q : Rel a r u v w x y z) :
    ∃ m : ℤ, 0≤m ∧ norm3 x y z=m^2 := by
  have he := rel_norm q
  rw [e] at he
  obtain ⟨s,hs⟩ := (Int.pow_dvd_pow_iff (n:=2) (by decide)).mp
    (show C^2 ∣ norm3 u v w ^2 from ⟨_,he.symm⟩)
  rw [hs,mul_pow] at he
  refine ⟨|s|,abs_nonneg _,?_⟩
  rw [sq_abs]
  exact mul_left_cancel₀ (pow_ne_zero 2 nc) he

end Next672.C150
#print axioms Next672.C150.norm_ne
#print axioms Next672.C150.norm_quot_square
