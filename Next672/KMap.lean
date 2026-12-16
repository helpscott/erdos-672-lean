import Next672.KSecant
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 10000
namespace Next672.K6
open NumberField Module
open scoped NumberField nonZeroDivisors

variable {x y u : M} {k : ℤ}
def ex (x : M) := x*θ/(x-θ)^2

lemma ex_unit (g : R3.Cong 4 x 2) : R3.U (x-θ) :=
  Place.U.of_v ((g.unit u2 (by decide)).v.sub vθ.g (by decide))

lemma ex_reg (g : R3.Cong 4 x 2) : R3.Reg (ex x) := by
  unfold ex
  rw [div_eq_mul_inv]
  exact ((g.reg (by decide) u2.reg).mul (regθ R3)).mul ((ex_unit g).pow 2).inv.reg

lemma ex_fixed (f : bar x=x) : bar (ex x)=ex x := by simp [ex,f]

lemma sextic_image (g : R3.Cong 4 x 2) (fx : bar x=x) (fy : bar y=y)
    (e : y^2=x^6-3*x^3+9) :
    ∃ Y, Eeq (ex x) Y ∧ bar Y=Y ∧ R3.Cong 6 Y 1 := by
  let Y:=y/(x-θ)^3
  have f : bar Y=Y := by simp [Y,fx,fy]
  have p : Eeq (ex x) Y := by
    have n := (ex_unit g).ne
    unfold Eeq Y ex
    field_simp
    linear_combination e+(x^3-3-θ^3)*θ3
  rcases (p.integral (ex_fixed fx) f (ex_reg g)).2 with c|c
  · exact ⟨_,p,f,c⟩
  · exact ⟨_,p.neg,by rw [map_neg,f],by simpa using c.neg⟩

lemma xp (g : R3.Cong 4 x 2) : R3.Cong 4 (x-θ) (-(1+θ)) := by
  apply (g.sub (.refl _ _ θ)).trans
  rw [Place.Cong,show (2:M)-θ- -(1+θ)=3 by ring]
  exact v3.g.mono (by decide)

lemma xq (g : R3.Cong 4 x 2) : R3.Cong 4 ((θ^2-2*x)^2) 1 := by
  have p : R3.Cong 4 (θ^2-2*x) (-1) := by
    apply ((Place.Cong.refl _ _ (θ^2)).sub (g.left u2.reg)).trans
    rw [Place.Cong,show θ^2-2*2- -1=θ^2-3 by ring]
    exact (vθ.g.pow 2).sub (v3.g.mono (by decide))
  simpa only [show (-1:M)^2=1 by ring] using p.pow (p.reg (by decide) R3.r1.neg) R3.r1.neg 2

lemma np_cube : R3.Cong 4 ((1+θ)^3) 1 := by
  rw [Place.Cong,show (1+θ)^3-1=3*(θ+θ^2)+θ^3 by ring]
  exact ((v3.g.mul_reg ((regθ R3).add ((regθ R3).pow 2))).mono (by decide)).add
    (vθ.g.pow' 3 (by decide))

lemma xden (g : R3.Cong 4 x 2) :
    R3.Cong 4 (((x-θ)^2*(2-θ)^2)^2*(1+θ)) 1 := by
  have t : R3.Cong 4 (2:M) 2 := .refl ..
  have a := (xp g).pow (ex_unit g).reg near_pos.neg.reg 2
  have b := (xp t).pow (ex_unit t).reg near_pos.neg.reg 2
  have c := a.mul b (near_pos.neg.reg.pow 2) ((ex_unit t).reg.pow 2)
  have r := (near_pos.neg.reg.pow 2).mul (near_pos.neg.reg.pow 2)
  apply ((c.pow (c.reg (by decide) r) r 2).right near_pos.reg).trans
  rw [show ((-(1+θ))^2*(-(1+θ))^2)^2*(1+θ)=((1+θ)^3)^3 by ring]
  exact np_cube.cube_plus (by decide) 3

lemma ex_gap (g : R3.Cong 4 x 2) (e : x-2=u*θ^k) (c : R3.Cong 4 (u^2) 1) :
    ∃ z, ex x-ex 2=z*θ^(k+1) ∧ R3.Cong 4 (z^2) (1+θ) := by
  have h := ex_unit g
  have t := ex_unit (show R3.Cong 4 2 2 from .refl ..)
  let D:=(x-θ)^2*(2-θ)^2
  have v : R3.U D := (h.pow 2).mul (t.pow 2)
  let z:=u*(θ^2-2*x)/D
  refine ⟨z,?_,?_⟩
  · have := h.ne;have := t.ne
    unfold ex z D
    rw [zpow_add₀ θne,zpow_one]
    field_simp
    linear_combination θ*(θ^2-2*x)*e
  · apply Place.Cong.mul_cancel (z:=D^2) _ (v.pow 2)
    rw [←mul_pow,show z*D=u*(θ^2-2*x) by unfold z;rw [div_mul_cancel₀ _ v.ne],
      mul_pow,mul_comm (1+θ)]
    exact (c.mul_one (xq g) (by decide)).trans (xden g).symm

theorem sextic_gap (g : R3.Cong 4 x 2) (fx : bar x=x) (fy : bar y=y)
    (p : y^2=x^6-3*x^3+9) (hk : 0≤k) (e : x-2=u*θ^k)
    (c : R3.Cong 4 (u^2) 1) : False := by
  have t : R3.Cong 4 (2:M) 2 := .refl ..
  have f : bar 2=2 := by simp [map_ofNat]
  obtain ⟨Y,hY,fY,cY⟩ := sextic_image g fx fy p
  obtain ⟨B,hB,fB,cB⟩ := sextic_image t f (y:=7) (by simp [map_ofNat]) (by norm_num)
  obtain ⟨z,l,d⟩ := ex_gap g e c
  exact separation hY hB (ex_fixed fx) fY (ex_fixed f) fB (ex_reg g) (ex_reg t) cY cB
    (by omega) l d

end Next672.K6
#print axioms Next672.K6.sextic_gap
