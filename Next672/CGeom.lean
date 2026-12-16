import Next672.CBox
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 6000
namespace Next672.C150
open scoped Matrix

def lin (t f : ℝ) (x y z : ℤ) : ℝ := x+t*y+f*z
def pair (t f : ℝ) (x y z : ℤ) : ℝ :=
  ((2*x-t*y-f*z)^2 + 3*(t*y-f*z)^2)/4

lemma roots_exist :
    ∃ t f : ℝ, 3.556<t ∧ t<3.557 ∧ 4.217<f ∧ f<4.218 ∧
      t^3=45 ∧ t^2=3*f ∧ f^2=5*t ∧ t*f=15 := by
  obtain ⟨t,h,ht⟩ := intermediate_value_Icc (f:=fun x : ℝ => x^3)
    (by norm_num : (3.55689:ℝ)≤3.55690) ((continuous_id.pow 3).continuousOn)
    (by norm_num : (45:ℝ) ∈ Set.Icc ((3.55689:ℝ)^3) (3.55690^3))
  obtain ⟨a,b⟩ := h
  change t^3=45 at ht
  refine ⟨t,t^2/3,by linarith,by linarith,by nlinarith,by nlinarith,ht,by ring,?_,?_⟩
  · linear_combination t/9 * ht
  · linear_combination ht/3

def Tiny (t f a r : ℝ) (u v w : ℤ) : Prop :=
  (u≠0 ∨ v≠0 ∨ w≠0) ∧
  (lin t f u v w)^2 ≤ 9*(a-r*t) ∧
  (pair t f u v w)^2 ≤ 27^2*(a^2+a*r*t+(r*t)^2)

lemma box_point {h D : ℤ} {t f α β : ℝ}
    (tprod : t*f=15) (oh : h≠0) (od : D≠0)
    (pa : 0<α) (pb : 0<β) (ef : α*β=((h:ℝ)^2*D)^2) (s l : ℤ) :
    ∃ i j k : ℤ, let u := h*(D*i-s*j-l*k); let v:=h*j
      (u≠0 ∨ v≠0 ∨ k≠0) ∧ (lin t f u v k)^2 ≤ 9*α ∧ (pair t f u v k)^2 ≤ 27^2*β := by
  let H : Mat := !![1,t,f; 2,-t,-f; 0,t,-f]
  let B : Mat := !![(h:ℝ)*D,-(h:ℝ)*s,-(h:ℝ)*l; 0,h,0; 0,0,1]
  let R := Real.sqrt α
  let T := Real.sqrt (Real.sqrt β)
  have rp : 0<R := Real.sqrt_pos.mpr pa
  have tp : 0<T := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr pb)
  have et : T^2=Real.sqrt β := Real.sq_sqrt (by positivity)
  have ert : R*T^2=|((h:ℝ)^2*D)| := by
    rw [et,show R=Real.sqrt α from rfl,←Real.sqrt_mul pa.le,ef,Real.sqrt_sq_eq_abs]
  let r : V := ![3*R,36/5*T,21/5*T]
  have pr (a : Fin 3) : 0<r a := by fin_cases a <;> simp [r] <;> positivity
  have det : (H*B).det=90*((h:ℝ)^2*D) := by
    rw [Matrix.det_mul]
    simp [H,B,Matrix.det_fin_three]
    linear_combination 6*(h:ℝ)^2*D * tprod
  have ne : (H*B).det≠0 := by
    rw [det]
    exact mul_ne_zero (by norm_num)
      (mul_ne_zero (pow_ne_zero _ (by exact_mod_cast oh)) (by exact_mod_cast od))
  have sm : |(H*B).det| < ∏ i, r i := by
    rw [det,abs_mul,←ert,Fin.prod_univ_succ]
    simp [r,Fin.prod_univ_succ]
    nlinarith [mul_pos rp (sq_pos_of_pos tp)]
  obtain ⟨z,hz,b⟩ := small_vec _ _ pr ne sm
  let i := z 0
  let j := z 1
  let k := z 2
  let u := h*(D*i-s*j-l*k)
  let v := h*j
  have ev : B *ᵥ (fun m => (z m:ℝ)) = ![(u:ℝ),(v:ℝ),(k:ℝ)] := by
    funext m
    fin_cases m <;> simp [B,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,u,v,i,j,k] <;> ring
  simp_rw [←Matrix.mulVec_mulVec,ev] at b
  have h0 : |lin t f u v k| ≤ 3*R := by
    simpa [lin,H,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,r,add_assoc] using b 0
  have h1 : |2*(u:ℝ)-t*v-f*k| ≤ 36/5*T := by
    simpa [H,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,r,sub_eq_add_neg,add_assoc] using b 1
  have h2 : |t*v-f*k| ≤ 21/5*T := by
    simpa [H,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,r,sub_eq_add_neg] using b 2
  refine ⟨i,j,k,?_,?_,?_⟩
  · change u≠0 ∨ v≠0 ∨ k≠0
    by_contra! e
    have je : j=0 := (mul_eq_zero.mp e.2.1).resolve_left oh
    have ie : i=0 := by
      have se := (mul_eq_zero.mp e.1).resolve_left oh
      rw [je,e.2.2,mul_zero,mul_zero,sub_zero,sub_zero] at se
      exact (mul_eq_zero.mp se).resolve_left od
    apply hz
    funext m
    fin_cases m
    · exact ie
    · exact je
    · exact e.2.2
  · change (lin t f u v k)^2 ≤ 9*α
    have hg := pow_le_pow_left₀ (abs_nonneg _) h0 2
    rwa [sq_abs,mul_pow,show R^2=α from Real.sq_sqrt pa.le,show (3:ℝ)^2=9 by norm_num] at hg
  · change (pair t f u v k)^2 ≤ 27^2*β
    have hg := pow_le_pow_left₀ (abs_nonneg _) h1 2
    have hh := pow_le_pow_left₀ (abs_nonneg _) h2 2
    rw [sq_abs] at hg hh
    have z1 : 0≤pair t f u v k := by unfold pair;positivity
    have z2 : pair t f u v k ≤ 27*T^2 := by unfold pair;nlinarith [sq_nonneg T]
    have res := pow_le_pow_left₀ z1 z2 2
    rwa [mul_pow,et,Real.sq_sqrt pb.le] at res

end Next672.C150
#print axioms Next672.C150.box_point
