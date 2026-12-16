import Next672.KScales
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 10000
namespace Next672.K6
open NumberField Module
open scoped NumberField nonZeroDivisors

variable {P : Place} {x y z A B : M} {n : ℤ}

lemma negative_val (e : y^2=x^3+(A*x+B)^2) (a : P.Reg A) (b : P.Reg B)
    (v : P.V x n) (l : n<0) : ∃ d : ℤ, 0<d ∧ P.V x (-2*d) ∧ P.V y (-3*d) := by
  have r : P.G (A*x+B) n := (a.mul_g v.g).add (b.g.mono l.le)
  have k : P.V (y^2) (3*n) := by
    rw [e]
    exact ((v.pow 3).congr (by norm_num)).add (r.pow 2) (by norm_num;omega)
  obtain ⟨m,w,u⟩ := pow_v 2 (by decide) k
  norm_num at u
  exact ⟨n-m,by omega,v.congr (by omega),w.congr (by omega)⟩

lemma Eeq.outside (h : Eeq x y) (_fx : bar x=x) (fy : bar y=y) (r : ¬R3.Reg x) :
    ∃ d : ℤ, 0<d ∧ R3.V x (-4*d) ∧ R3.V y (-6*d) := by
  have nx : x≠0 := fun e => r (e.symm ▸ R3.r0)
  have v := R3.val nx
  have l : R3.ord x<0 := by by_contra! u;exact r (v.g.reg u)
  obtain ⟨d,u,a,b⟩ := negative_val (A:=3) (B:=1) h (v3.g.reg (by decide)) R3.r1 v l
  obtain ⟨k,hk⟩ := even_fixed b fy
  have ev : Even d := Int.even_iff.mpr (by omega)
  obtain ⟨m,um⟩ := ev
  exact ⟨m,by omega,a.congr (by omega),b.congr (by omega)⟩

lemma Eeq.neg (h : Eeq x y) : Eeq x (-y) := by unfold Eeq;rw [neg_sq];exact h

lemma Eeq.al_sign (_h : Eeq x y) (g : R3.Reg x) (r : R3.Cong 6 y 1) :
    Sign 6 (al x y) := by
  right
  rw [Place.Cong,show al x y - -1=(y-1)+(3*x+3) by unfold al;ring]
  exact r.g.add ((v3.g.mul_reg g).add v3.g)

lemma Eeq.frac_scale (h : Eeq x y) (fx : bar x=x) (fy : bar y=y)
    (r : ¬R3.Reg x) :
    ∃ z : M, z≠0 ∧ bar z=z ∧ Sign 6 (al x y*z^3) := by
  obtain ⟨d,u,a,b⟩ := h.outside fx fy r
  let z:=θ^d
  have nz : z≠0 := zpow_ne_zero _ θne
  have fz : bar z=z := by rw [show z=θ^d from rfl,map_zpow₀,barθ]
  have vz : R3.V z (2*d) := (vθ.zpow d).congr (by ring)
  have ax : R3.U (x*z^2) := Place.U.of_v ((a.mul (vz.pow 2)).congr (by norm_num;ring))
  have d0 : R3.G ((3*x+1)*z^3) 6 := by
    rw [show (3*x+1)*z^3=3*(x*z^2)*z+z^3 by ring]
    exact ((v3.g.mul_reg ax.reg).mul_reg (vz.g.reg (by omega))).add
      (vz.g.pow' 3 (by norm_num;omega))
  have c : R3.Cong 6 ((y*z^3)^2) ((x*z^2)^3) := by
    rw [Place.Cong,show (y*z^3)^2-(x*z^2)^3=((3*x+1)*z^3)^2 by rw [mul_pow y,h];ring]
    exact d0.pow' 2 (by decide)
  have g : Sign 6 (y*z^3) := sign_sq
    ((show Sign 6 ((x*z^2)^3) from sign_cube ax (by rw [map_mul,map_pow,fx,fz])).of_cong c.symm)
  refine ⟨z,nz,fz,g.of_cong ?_⟩
  rw [al,add_mul]
  exact (Place.Cong.Gadd d0 _).symm

lemma al_fixed (fx : bar x=x) (fy : bar y=y) : bar (al x y)=al x y := by
  simp [al,fx,fy,map_ofNat]

theorem Eeq.alpha (h : Eeq x y) (hx : x≠0) (fx : bar x=x) (fy : bar y=y) :
    ∃ i : Fin 3, Cb (al x y) (2^i.val) := by
  by_cases g : R3.Reg x
  · rcases (h.integral fx fy g).2 with r|r
    · exact first_reps (h.first hx fx fy) (h.al_sign g r) (al_fixed fx fy)
    · have f : bar (-y)= -y := by rw [map_neg,fy]
      obtain ⟨i,e⟩ := first_reps (h.neg.first hx fx f)
        (h.neg.al_sign g (by simpa using r.neg)) (al_fixed fx f)
      have p : al x y * al x (-y)=(-x)^3 := by
        rw [show al x (-y)= -(y-(3*x+1)) by unfold al;ring,mul_neg,h.prod];ring
      have a : Cb (al x y) (al x (-y)^2) := by
        have nz := h.neg.nz hx
        exact ⟨-x/al x (-y),div_ne_zero (neg_ne_zero.mpr hx) nz,
          by rw [div_pow,p.symm];field_simp⟩
      refine ⟨⟨_,Nat.mod_lt (i.val*2) (by decide)⟩,?_⟩
      have c := a.trans (e.pow 2)
      rw [←pow_mul] at c
      exact c.trans (Cb.reduce _ u2.ne _)
  · obtain ⟨z,hz,fz,sg⟩ := h.frac_scale fx fy g
    obtain ⟨i,e⟩ := first_reps ((h.first hx fx fy).cb (Cb.drop hz _)) sg
      (by rw [map_mul,map_pow,fz,al_fixed fx fy])
    exact ⟨_,(Cb.drop hz _).symm.trans e⟩

end Next672.K6
#print axioms Next672.K6.Eeq.alpha
