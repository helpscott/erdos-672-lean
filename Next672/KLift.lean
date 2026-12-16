import Next672.KFormal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 10000
namespace Next672.K6
open NumberField Module
open scoped NumberField nonZeroDivisors

variable {x y u v h t U V : M} {d k : ℤ}
def Pull (x U : M) : Prop := 9*x*U^2=U^3-36*U^2+324*U-972

lemma lift_eq (z : h^3+6*h^2+12*h+3*x*h+6=0) (s : t^2=(h+2)^2+4*x)
    (m : h≠0) : Pull x (-18/h) ∧ Deq (-18/h) (27*t/h) := by
  have q : 3*h*t^2+h^3+12*h^2+36*h+24=0 := by rw [s];linear_combination 4*z
  constructor
  · unfold Pull
    field_simp
    linear_combination 972*z
  · unfold Deq
    rw [mul_pow w,w2]
    field_simp
    linear_combination 243*q

lemma Deep.lift (g : Deep x y d) : ∃ U V : M, U≠0 ∧ bar U=U ∧ bar V=V ∧
    Pull x U ∧ Deq U V := by
  obtain ⟨u,hu,fu,e⟩ := g.cube.fixed (g.eq.nz g.nx) (al_fixed g.fx g.fy) (map_one _)
  rw [one_mul] at e
  let v := x/u
  have fv : bar v=v := by simp [v,g.fx,fu]
  have uv : u*v=x := by unfold v;rw [mul_div_cancel₀ _ hu]
  have eq : y-(3*x+1)=v^3 := by
    apply mul_left_cancel₀ (g.eq.nz g.nx)
    rw [g.eq.prod,e,←mul_pow,uv]
  have p : (u-v)^3+3*x*(u-v)=6*x+2 := by
    unfold al at e
    linear_combination eq - e -3*(u-v)*uv
  let h:=u-v-2
  have z : h^3+6*h^2+12*h+3*x*h+6=0 := by unfold h;linear_combination p
  have m : h≠0 := by intro q;rw [q] at z;norm_num at z
  have s : (u+v)^2=(h+2)^2+4*x := by unfold h;linear_combination 4*uv
  refine ⟨-18/h,27*(u+v)/h,div_ne_zero (by norm_num) m,?_,?_,lift_eq z s m⟩ <;>
    simp [h,fu,fv,map_ofNat]

lemma v36 : R3.V 36 12 := by rw [show (36:M)=6^2 by ring];exact v6.pow 2
lemma v324 : R3.V 324 24 := by rw [show (324:M)=162*2 by ring];exact v162.mulU u2
lemma v972 : R3.V 972 30 := by rw [show (972:M)=243*4 by ring];exact v243.mulU u4

lemma Pull.diff (g : Pull x U) (v : R3.V U k) (l : k≤8) :
    R3.G (9*x-U) (k+4) := by
  have e : (9*x-U)*U^2= -36*U^2+324*U-972 := by unfold Pull at g;linear_combination g
  have s : R3.G ((9*x-U)*U^2) (3*k+4) := by
    rw [e]
    exact ((v36.neg.g.mul' (v.g.pow 2) (by norm_num;omega)).add
      (v324.g.mul' v.g (by omega))).sub (v972.g.mono (by omega))
  have a := s.div' (v.pow 2) (by norm_num;omega : k+4≤3*k+4-↑(2:ℕ)*k)
  rwa [mul_div_cancel_right₀ _ (pow_ne_zero _ v.ne)] at a

def normX (x : M) (d : ℤ) := x*θ^(2*d)

theorem Pull.leading (h : Deep x y d) (g : Pull x U) (v : R3.V U k) (l : k≤8) :
    k=4*(3-d) ∧ R3.Cong 4 (normX x d) (U/θ^(2*(3-d))) := by
  have a : R3.Cong (k+4) (9*x) U := g.diff v l
  have e := (a.val v (by omega)).unq (v9.mul h.vx)
  have t : k=4*(3-d) := by omega
  refine ⟨t,?_⟩
  have b := a.g.div' (zθ (2*(3-d))) (by omega : (4:ℤ)≤k+4-2*(2*(3-d)))
  rw [sub_div] at b
  have z : 9*x/θ^(2*(3-d))=normX x d := by
    rw [normX,mul_comm (9:M),mul_div_assoc,show (9:M)=θ^(6:ℤ) by
      rw [show (6:ℤ)=↑(3:ℕ)*(2:ℤ) by decide,zpow_mul,zpow_natCast,θ3];norm_num,
      zθ_div,show 6-2*(3-d)=2*d by ring]
  rw [z] at b
  exact b

end Next672.K6
#print axioms Next672.K6.Deep.lift
#print axioms Next672.K6.Pull.leading
