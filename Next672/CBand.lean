import Next672.CGeom
import Next672.CFinite
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 6000
namespace Next672.C150
variable {u v w x y z a r : ℤ} {t f : ℝ}

lemma norm_real (t3 : t^3=45) (f3 : f^3=75) (tf : t*f=15) (x y z : ℤ) :
    lin t f x y z * pair t f x y z = ((norm3 x y z:ℤ):ℝ) := by
  unfold lin pair norm3
  push_cast
  linear_combination (y:ℝ)^3*t3 + (z:ℝ)^3*f3 - 3*x*y*z*tf

lemma lin_rel (t2 : t^2=3*f) (f2 : f^2=5*t) (tf : t*f=15)
    (q : Rel a r u v w x y z) :
    ((a:ℝ)-r*t)*lin t f x y z = (lin t f u v w)^2 := by
  have e1 : (a:ℝ)*x-15*r*z=(u:ℝ)^2+30*v*w := by exact_mod_cast q.1
  have e2 : (a:ℝ)*y-r*x=2*u*v+5*w^2 := by exact_mod_cast q.2.1
  have e3 : (a:ℝ)*z-3*r*y=2*u*w+3*v^2 := by exact_mod_cast q.2.2
  unfold lin
  linear_combination e1+t*e2+f*e3-((r:ℝ)*y+(v:ℝ)^2)*t2-
    ((r:ℝ)*z+2*v*w)*tf-(w:ℝ)^2*f2

lemma scalar_bd {L p v : ℝ} (a : 0≤L) (b : L≤9) (s : p≤27^2)
    (d : (3*v-L)^2≤4*p) : -21≤v ∧ v≤21 := by
  constructor
  · nlinarith [sq_nonneg (3*v-L+54)]
  · nlinarith [sq_nonneg (3*v-L-54)]

lemma band_of_pair (lt : 3.556<t) (ut : t<3.557) (lf : 4.217<f) (uf : f<4.218)
    (p1 : 0≤lin t f x y z) (p2 : lin t f x y z≤9) (p3 : pair t f x y z≤27^2) :
    Band x y z := by
  have e1 := scalar_bd (v:=(x:ℝ)) p1 p2 p3 (by
    unfold lin pair
    nlinarith [sq_nonneg (t*y-f*z)])
  have e2 := scalar_bd (v:=t*y) p1 p2 p3 (by
    unfold lin pair
    nlinarith [sq_nonneg ((x:ℝ)-f*z)])
  have e3 := scalar_bd (v:=f*z) p1 p2 p3 (by
    unfold lin pair
    nlinarith [sq_nonneg ((x:ℝ)-t*y)])
  have e1i : -21≤x ∧ x≤21 := by exact_mod_cast e1
  have e2i : -5≤y ∧ y≤5 := by
    constructor
    · by_contra! h
      have b : (y:ℝ)≤ -6 := by exact_mod_cast (show y≤ -6 by omega)
      nlinarith
    · by_contra! h
      have b : (6:ℝ) ≤ y := by exact_mod_cast (show 6≤y by omega)
      nlinarith
  have e3i : -4≤z ∧ z≤4 := by
    constructor
    · by_contra! h
      have b : (z:ℝ)≤ -5 := by exact_mod_cast (show z≤ -5 by omega)
      nlinarith
    · by_contra! h
      have b : (5:ℝ) ≤ z := by exact_mod_cast (show 5≤z by omega)
      nlinarith
  have yt : -5≤(y:ℝ) ∧ (y:ℝ)≤5 := by exact_mod_cast e2i
  have zt : -4≤(z:ℝ) ∧ (z:ℝ)≤4 := by exact_mod_cast e3i
  have dy : |(3557-1000*t)*(y:ℝ)| ≤ 5 := by
    rw [abs_mul]
    exact le_trans (mul_le_mul (by rw [abs_le];constructor <;> linarith : |3557-1000*t| ≤ 1)
      (abs_le.mpr yt) (abs_nonneg _) (by norm_num)) (by norm_num)
  have dz : |(4217-1000*f)*(z:ℝ)| ≤ 4 := by
    rw [abs_mul]
    exact le_trans (mul_le_mul (by rw [abs_le];constructor <;> linarith : |4217-1000*f| ≤ 1)
      (abs_le.mpr zt) (abs_nonneg _) (by norm_num)) (by norm_num)
  rw [abs_le] at dy dz
  unfold lin at p1 p2
  have e : -10≤1000*(x:ℝ)+3557*y+4217*z ∧ 1000*(x:ℝ)+3557*y+4217*z≤9010 :=
    ⟨by linarith only [p1,dy,dz],by linarith only [p2,dy,dz]⟩
  exact ⟨e1i.1,e1i.2,e2i.1,e2i.2,e3i.1,e3i.2,by exact_mod_cast e⟩

theorem small_square (lt : 3.556<t) (ut : t<3.557) (lf : 4.217<f) (uf : f<4.218)
    (t3 : t^3=45) (t2 : t^2=3*f) (f2 : f^2=5*t) (tf : t*f=15)
    (pa : 0 < (a:ℝ)-r*t) (pb : 0 < (a:ℝ)^2+a*r*t+(r*t)^2)
    (e : Tiny t f a r u v w) (q : Rel a r u v w x y z)
    (sh : Shape a r) {C : ℤ} (nc : C≠0) (ee : a^3-45*r^3=C^2) :
    IsSq x y z := by
  have f3 : f^3=75 := by linear_combination f*f2 + 5*tf
  have nz := norm_ne _ _ _ e.1
  have n := rel_norm q
  have ne : norm3 x y z ≠ 0 := by
    intro h
    rw [h,mul_zero] at n
    exact pow_ne_zero 2 nz n.symm
  have realn : ((a:ℝ)^3-45*r^3)*((norm3 x y z:ℤ):ℝ)=((norm3 u v w:ℤ):ℝ)^2 := by
    exact_mod_cast n
  rw [←norm_real t3 f3 tf,←norm_real t3 f3 tf,mul_pow] at realn
  have de : (a:ℝ)^3-45*r^3=(a-r*t)*((a:ℝ)^2+a*r*t+(r*t)^2) := by
    linear_combination (r:ℝ)^3*t3
  have eq := lin_rel t2 f2 tf q
  have p1 : 0≤lin t f x y z := nonneg_of_mul_nonneg_right (eq.symm ▸ sq_nonneg _) pa
  have p2 : lin t f x y z ≤ 9 := by
    apply le_of_mul_le_mul_left _ pa
    rw [eq,mul_comm _ (9:ℝ)]
    exact e.2.1
  have lin_ne : lin t f u v w ≠ 0 := by
    intro h
    have k := norm_real t3 f3 tf u v w
    rw [h,zero_mul] at k
    exact nz (by exact_mod_cast k.symm)
  have pr : ((a:ℝ)^2+a*r*t+(r*t)^2)*pair t f x y z=(pair t f u v w)^2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 lin_ne)
    rw [←realn,←eq,de]
    ring
  have p3 : pair t f x y z ≤ 27^2 := by
    apply le_of_mul_le_mul_left _ pb
    rw [pr,mul_comm _ ((27:ℝ)^2)]
    exact e.2.2
  obtain ⟨m,_,me⟩ := norm_quot_square nc ee q
  exact square_factor (band_of_pair lt ut lf uf p1 p2 p3) sh q me ne
end Next672.C150
#print axioms Next672.C150.small_square
