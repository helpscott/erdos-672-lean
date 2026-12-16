import Next672.CNorm
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 6000
namespace Next672.C150

def slice (a r u v w : ℤ) := 3*r^2*u + 3*a*r*v + a^2*w

def X (a r U V W : ℤ) := a^2*U + 45*r^2*V + 15*a*r*W
def Y (a r U V W : ℤ) := a*r*U + a^2*V + 15*r^2*W
def Z (a r U V W : ℤ) := 3*r^2*U + 3*a*r*V + a^2*W

variable {a r c h D u v w : ℤ}

lemma make_lattice (a : ℤ) (co : IsCoprime D (3*r^2*h)) :
    ∃ s l : ℤ, ∀ i j k : ℤ, D ∣ slice a r (h*(D*i-s*j-l*k)) (h*j) k := by
  obtain ⟨p,q,pq⟩ := co
  refine ⟨q*(3*a*r*h),q*a^2,fun i j k => ⟨3*r^2*h*i+p*(3*a*r*h*j+a^2*k),?_⟩⟩
  unfold slice
  linear_combination -(3*a*r*h*j+a^2*k)*pq

lemma good_dvd (co : IsCoprime D (3*r^2*h)) (eq : a^3-45*r^3=(h^2*D)^2)
    (sv : D ∣ slice a r u v w) :
    let U := u^2+30*v*w
    let V := 2*u*v+5*w^2
    let W := 2*u*w+3*v^2
    D^2 ∣ X a r U V W ∧ D^2 ∣ Y a r U V W ∧ D^2 ∣ Z a r U V W := by
  intro U V W
  have co3 := co.of_mul_right_left.of_mul_right_left
  have cor : IsCoprime D r := by
    have m := co.of_mul_right_left.of_mul_right_right
    rw [sq] at m
    exact m.of_mul_right_left
  have dv : D^2 ∣ a^3-45*r^3 := by rw [eq,mul_pow];exact dvd_mul_left _ _
  have z : D^2 ∣ Z a r U V W := by
    apply (IsCoprime.pow_left co.of_mul_right_left).dvd_of_dvd_mul_left
    rw [show 3*r^2*Z a r U V W =
        (slice a r u v w)^2-(a^3-45*r^3)*(a*w^2+6*r*v*w) by
      dsimp only [Z,slice,U,V,W];ring]
    exact dvd_sub (pow_dvd_pow_of_dvd sv 2) (dvd_mul_of_dvd_left dv _)
  have y : D^2 ∣ Y a r U V W := by
    apply (co3.mul_right cor).pow_left.dvd_of_dvd_mul_left
    rw [show 3*r*Y a r U V W = a*Z a r U V W-(a^3-45*r^3)*W by unfold Y Z;ring]
    exact dvd_sub (dvd_mul_of_dvd_right z _) (dvd_mul_of_dvd_left dv _)
  have x : D^2 ∣ X a r U V W := by
    apply cor.pow_left.dvd_of_dvd_mul_left
    rw [show r*X a r U V W = a*Y a r U V W-(a^3-45*r^3)*V by unfold X Y;ring]
    exact dvd_sub (dvd_mul_of_dvd_right y _) (dvd_mul_of_dvd_left dv _)
  exact ⟨x,y,z⟩

lemma five_dvd (bad : h=1 ∨ (h=5 ∧ 25 ∣ a ∧ 5 ∣ r))
    (hu : h ∣ u) (hv : h ∣ v) (w : ℤ) :
    let U := u^2+30*v*w
    let V := 2*u*v+5*w^2
    let W := 2*u*w+3*v^2
    (h^2)^2 ∣ X a r U V W ∧ (h^2)^2 ∣ Y a r U V W ∧ (h^2)^2 ∣ Z a r U V W := by
  rcases bad with rfl|⟨rfl,⟨c,rfl⟩,⟨b,rfl⟩⟩
  · simp
  obtain ⟨i,rfl⟩ := hu
  obtain ⟨j,rfl⟩ := hv
  let A := i^2+6*j*w
  let B := 10*i*j+w^2
  let C := 2*i*w+15*j^2
  refine ⟨⟨25*c^2*A+9*b^2*B+15*c*b*C,?_⟩,⟨5*c*b*A+5*c^2*B+3*b^2*C,?_⟩,
    ⟨3*b^2*A+3*c*b*B+5*c^2*C,?_⟩⟩ <;> dsimp only [X,Y,Z,A,B,C] <;> ring

theorem quotient_exists (bad : h=1 ∨ (h=5 ∧ 25 ∣ a ∧ 5 ∣ r))
    (co : IsCoprime D (3*r^2*h)) (eq : a^3-45*r^3=(h^2*D)^2)
    (ne : h^2*D ≠ 0) (hu : h ∣ u) (hv : h ∣ v) (sv : D ∣ slice a r u v w) :
    ∃ x y z : ℤ, Rel a r u v w x y z := by
  have join {p : ℤ} (e : D^2 ∣ p) (f : (h^2)^2 ∣ p) : (h^2*D)^2 ∣ p := by
    rw [mul_pow]
    exact co.of_mul_right_right.symm.pow_left.pow_left.pow_right.mul_dvd f e
  obtain ⟨ex,ey,ez⟩ := good_dvd co eq sv
  obtain ⟨fx,fy,fz⟩ := five_dvd bad hu hv w
  obtain ⟨x,xx⟩ := join ex fx
  obtain ⟨y,yy⟩ := join ey fy
  obtain ⟨z,zz⟩ := join ez fz
  unfold X at xx
  unfold Y at yy
  unfold Z at zz
  refine ⟨x,y,z,?_,?_,?_⟩
  · apply mul_left_cancel₀ (pow_ne_zero 2 ne)
    linear_combination -a*xx+15*r*zz+(u^2+30*v*w)*eq
  · apply mul_left_cancel₀ (pow_ne_zero 2 ne)
    linear_combination -a*yy+r*xx+(2*u*v+5*w^2)*eq
  · apply mul_left_cancel₀ (pow_ne_zero 2 ne)
    linear_combination -a*zz+3*r*yy+(2*u*w+3*v^2)*eq
end Next672.C150
#print axioms Next672.C150.quotient_exists
