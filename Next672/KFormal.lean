import Next672.KBeta
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 10000
namespace Next672.K6
open NumberField Module
open scoped NumberField nonZeroDivisors

variable {x y z a b c : M} {d n m : ℤ}

lemma zθ (n : ℤ) : R3.V (θ^n) (2*n) := (vθ.zpow _).congr (by ring)
lemma zθ_fix (n : ℤ) : bar (θ^n)=θ^n := by simp
lemma zθ_ne (n : ℤ) : θ^n≠0 := zpow_ne_zero _ θne
lemma zθ_mul (n m : ℤ) : θ^n*θ^m=θ^(n+m) := (zpow_add₀ θne ..).symm
lemma zθ_div (n m : ℤ) : θ^n/θ^m=θ^(n-m) := (zpow_sub₀ θne ..).symm
lemma zθ_pow (n : ℤ) (k : ℕ) : (θ^n)^k=θ^(n*(k:ℤ)) := by rw [zpow_mul,zpow_natCast]

lemma read3 (ha : R3.Reg a) (fa : bar a=a) (g : R3.Cong 1 (a^3) 1) :
    R3.Cong 6 (a^3) 1 := by
  have u : R3.U a := by
    rcases ha.cases with h|h
    · exact ((g.unit R3.u1 (by decide)).not_g (h.pow' 3 (by decide))).elim
    · exact h
  exact (show Sign 6 (a^3) from sign_cube u fa).yes g (by decide)

lemma no_cube_two (fa : bar a=a) (h : R3.Cong 10 (a^3) 2) : False := by
  have t := h.unit u2 (by decide)
  obtain ⟨j,v,l⟩ := pow_v 3 (by decide) t.v
  have ua := Place.U.of_v (v.congr (by norm_num at l;omega))
  have neg : R3.Cong 2 a (-1) := by
    rcases sign_fixed ua fa with g|g
    · have d := ((g.cube_plus (by decide) 3).symm.trans (h.mono (by decide))).g
      rw [show (1:M)-2= -1 by ring] at d
      exact (R3.u1.neg.not_g (d.mono (by decide))).elim
    · exact g
  let z := (a+1)/θ
  have fz : bar z=z := by simp [z,fa]
  have rz : R3.Reg z := by
    have r : R3.G (a+1) 2 := by simpa [Place.Cong] using neg
    exact (r.div vθ).reg (by decide)
  have e : a= -1+θ*z := by unfold z;rw [mul_div_cancel₀ _ θne];ring
  have r : R3.G (z^3-1+θ*z-θ^2*z^2) 4 := by
    have u : a^3-2=3*(z^3-1+θ*z-θ^2*z^2) := by
      rw [e];linear_combination z^3*θ3
    have k := h.g.div' v3 (by decide : (4:ℤ)≤10-6)
    rw [u,mul_div_cancel_left₀ _ v3.ne] at k
    exact k
  have k : R3.G (z^3-1+θ*z) 4 := by
    simpa using r.add ((vθ.g.pow' 2 (by decide : (4:ℤ)≤↑(2:ℕ)*2)).mul_reg (rz.pow 2))
  have g : R3.Cong 1 (z^3) 1 := by
    rw [Place.Cong]
    simpa using (k.mono (by decide : (1:ℤ)≤4)).sub ((vθ.g.mul_reg rz).mono (by decide))
  have c := read3 rz fz g
  have u := c.unit R3.u1 (by decide)
  obtain ⟨d,v',l'⟩ := pow_v 3 (by decide) u.v
  have uz := Place.U.of_v (v'.congr (by norm_num at l';omega))
  exact (vθ.mulU uz).not_g (by
    simpa using (k.mono (by decide : (3:ℤ)≤4)).sub (c.g.mono (by decide)))

lemma local_cube (fx : bar x=x) (h : R3.Cong 10 x 1) (e : Cb x 2) : False := by
  have u := h.unit R3.u1 (by decide)
  obtain ⟨a,ha,fa,w⟩ := e.symm.fixed u2.ne (by simp [map_ofNat]) fx
  have v := R3.val ha
  have l := u2.v.unq (w.symm ▸ u.v.mul (v.pow 3))
  have g := (v.pow 3).g.reg (by norm_num at l ⊢;omega)
  apply no_cube_two fa
  rw [w]
  simpa using h.symm.right g

lemma cube_first (fx : bar x=x) (h : R3.Cong 10 x 1)
    (g : ∃ i : Fin 3,Cb x (2^i.val)) : Cb x 1 := by
  obtain ⟨i,e⟩ := g
  fin_cases i
  · simpa using e
  · exact (local_cube fx h (by simpa using e)).elim
  · change Cb x ((2:M)^2) at e
    have p : Cb (x^2) 2 := by
      have r := e.pow 2
      rw [←pow_mul] at r
      exact r.trans (Cb.fourth u2.ne)
    exact (local_cube (by rw [map_pow,fx]) (h.cube_plus (by decide) 2) p).elim

structure Deep (x y : M) (d : ℤ) : Prop where
  eq : Eeq x y
  fx : bar x=x
  fy : bar y=y
  pos : 0<d
  vx : R3.V x (-4*d)
  vy : R3.V y (-6*d)

namespace Deep

lemma nx (h : Deep x y d) : x≠0 := h.vx.ne
lemma ny (h : Deep x y d) : y≠0 := h.vy.ne
lemma slope (h : Deep x y d) : R3.V (y/x) (-2*d) := (h.vy.div h.vx).congr (by ring)
lemma slope_add (h : Deep x y d) : R3.V (y/x+1) (-2*d) :=
  h.slope.add R3.r1.g (by have := h.pos;omega)
lemma slope_id (h : Deep x y d) :
    (y/x+1)^3 - al x y = (3*x+1)^2*(y/x+3)/x^2+3*(y/x) := by
  have hx := h.nx
  have e := h.eq
  unfold Eeq at e
  unfold al
  field_simp
  linear_combination (y+3*x)*e

lemma almost (h : Deep x y d) : R3.Cong 10 (al x y / (y/x+1)^3) 1 := by
  have pd := h.pos
  have a : R3.G (3*x+1) (-4*d+4) := ((v3.g.mul h.vx.g).mono (by omega)).add
    (R3.r1.g.mono (by omega))
  have b := h.slope.add v3.g (by omega)
  have c : R3.G ((y/x+1)^3 - al x y) (-6*d+10) := by
    rw [h.slope_id]
    exact (((a.pow 2).mul b.g).div' (h.vx.pow 2) (by norm_num;omega)).add
      (v3.g.mul' h.slope.g (by omega))
  rw [Place.Cong,div_sub_one (pow_ne_zero _ h.slope_add.ne),←neg_sub]
  exact c.neg.div' (h.slope_add.pow 3) (by norm_num;omega)

theorem cube (h : Deep x y d) : Cb (al x y) 1 := by
  let r:=y/x+1
  have c : Cb (al x y / r^3) (al x y) := by
    rw [div_eq_mul_inv,←inv_pow];exact Cb.drop (inv_ne_zero h.slope_add.ne) _
  obtain ⟨i,g⟩ := h.eq.alpha h.nx h.fx h.fy
  exact c.symm.trans (cube_first (by rw [map_div₀,map_pow,al_fixed h.fx h.fy];simp [r,h.fx,h.fy])
    h.almost ⟨i,c.trans g⟩)
end Deep
end Next672.K6
#print axioms Next672.K6.Deep.cube
