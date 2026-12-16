import Next672.KClasses
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 10000
namespace Next672.K6
open NumberField Module
open scoped NumberField nonZeroDivisors

variable {P : Place} {x y z u v : M} {n m : ℤ}

lemma pow_v (k : ℕ) (hk : k≠0) (e : P.V (x^k) n) :
    ∃ b : ℤ, P.V x b ∧ k*b=n := by
  have nz : x≠0 := by intro h;apply e.ne;rw [h,zero_pow hk]
  exact ⟨_,P.val nz,((P.val nz).pow k).unq e⟩
lemma pow_g (k : ℕ) (_hk : k≠0) (e : P.G (x^k) n) (l : ∀ b : ℤ, n≤k*b → m≤b) :
    P.G x m := by
  by_cases z : x=0
  · rw [z];exact P.g0 _
  have v:=P.val z
  exact v.g.mono (l _ ((v.pow k).le e))
lemma square_four (f : bar y=y) (h : R3.V (y^2) n) : (4:ℤ)∣n := by
  obtain ⟨b,v,e⟩ := pow_v 2 (by decide) h
  obtain ⟨r,hr⟩ := even_fixed v f
  norm_num at e
  omega
lemma V_sqReg (h : P.Reg (x^2)) : P.Reg x :=
  (pow_g 2 (by decide) h.g (m:=0) (by intro b u;norm_num at u;omega)).reg le_rfl
lemma sq_unit (h : P.U (x^2)) : P.U x := by
  obtain ⟨b,v,e⟩ := pow_v 2 (by decide) h.v
  apply Place.U.of_v
  exact v.congr (by norm_num at e;omega)
lemma v6 : R3.V 6 6 := by rw [show (6:M)=3*2 by ring];exact v3.mulU u2
lemma v9 : R3.V 9 12 := by rw [show (9:M)=3*3 by ring];exact v3.mul v3
lemma vw : R3.V w 3 := vr.pow 3
lemma v27 : R3.V 27 18 := by rw [show (27:M)=3^3 by ring];exact v3.pow 3
lemma C6_neg (h : R3.U x) : ¬R3.Cong 1 (x^2) (-1) := by
  have g : R3.Cong 1 (x^2) 1 := by
    rcases sign3 h with r|r
    · exact r.cube_plus (by decide) _
    · simpa only [show (-1:M)^2=1 by ring] using r.pow h.reg R3.r1.neg 2
  intro e
  have d := (g.symm.trans e).g
  rw [show (1:M)- -1=2 by ring] at d
  exact u2.not_g d

lemma sign_sq (h : Sign 6 (y^2)) : Sign 6 y := by
  have u := sq_unit (h.unit (by decide))
  rcases h with e|e
  · have h1 := e.g
    rw [show y^2-1=(y-1)*(y+1) by ring] at h1
    rcases sign3 u with g|g
    · have k : R3.U (y+1) := by rw [show y+1=2+(y-1) by ring];exact u2.addG g.g (by decide)
      exact .inl (by simpa [Place.Cong,mul_div_cancel_right₀ _ k.ne] using h1.div_u k)
    · have k : R3.U (y-1) := by rw [show y-1= -2+(y- -1) by ring];exact u2.neg.addG g.g (by decide)
      have d := h1.div_u k
      rw [mul_div_cancel_left₀ _ k.ne] at d
      exact .inr (by simpa [Place.Cong] using d)
  · exact (C6_neg u (e.mono (by decide))).elim

lemma fixed_cases (h : R3.Reg x) (fx : bar x=x) : R3.G x 2 ∨ R3.U x := by
  rcases h.cases with l|l
  · exact .inl (raise_fixed l fx (by decide))
  · exact .inr l

lemma sing_zero (h : y^2=3-9*z+6*z^2+z^3) (fy : bar y=y) (g : R3.G z 4) : False := by
  have v : R3.V (y^2) 6 := by
    rw [h]
    exact ((v3.sub (v9.g.mul g) (by decide)).add (v6.g.mul (g.pow 2)) (by decide)).add
      (g.pow 3) (by decide)
  exact (by decide : ¬(4:ℤ)∣6) (square_four fy v)

lemma sing_unit (h : y^2=3-9*z+6*z^2+z^3) (fy : bar y=y) (fz : bar z=z)
    (g : R3.V z 2) : False := by
  have q := Place.U.of_v (g.div vθ)
  have e : 3*(z/θ)^3=z^3 := by
    rw [div_pow,θ3];field_simp
  rcases sign_cube q (by rw [map_div₀,fz,barθ]) with u|u
  · have c := v3.g.mul u.g
    rw [mul_sub,e,mul_one] at c
    have v : R3.V (y^2) 6 := by
      rw [h,show (3:M)-9*z+6*z^2+z^3=6+(z^3-3)-9*z+6*z^2 by ring]
      exact ((v6.add c (by decide)).sub (v9.g.mul g.g) (by decide)).add
        (v6.g.mul (g.g.pow 2)) (by decide)
    exact (by decide : ¬(4:ℤ)∣6) (square_four fy v)
  · have c := v3.g.mul u.g
    rw [mul_sub,e,mul_neg,mul_one] at c
    have v : R3.V (y^2) 10 := by
      rw [h,show (3:M)-9*z+6*z^2+z^3=6*z^2+(z^3- -3)-9*z by ring]
      exact (((v6.mul (g.pow 2)).congr (by decide : (6:ℤ)+↑(2:ℕ)*2=10)).add c
        (by decide)).sub (v9.g.mul g.g) (by decide)
    exact (by decide : ¬(4:ℤ)∣10) (square_four fy v)

lemma nonsing (h : Eeq x y) (fx : bar x=x) (fy : bar y=y) (l : R3.Cong 2 x (-1)) : False := by
  let z:=x- -1
  have f : bar z=z := by simp [z,fx]
  have e : y^2=3-9*z+6*z^2+z^3 := by rw [h];unfold z;ring
  by_cases g : R3.G z 3
  · exact sing_zero e fy (raise_fixed g f (by decide))
  exact sing_unit e fy f (Place.exact_of l.g g)

lemma Eeq.integral (h : Eeq x y) (fx : bar x=x) (fy : bar y=y) (l : R3.Reg x) :
    R3.G x 2 ∧ Sign 6 y := by
  have c : R3.Cong 6 ((3*x+1)^2) 1 :=
    (Place.Cong.addG (v3.g.mul_reg l) 1).cube_plus (by decide) 2
  rcases fixed_cases l fx with u|u
  · refine ⟨u,sign_sq (.inl ?_)⟩
    rw [h];exact (Place.Cong.addG (u.pow' 3 (by decide)) _).trans c
  rcases sign_fixed u fx with g|g
  · have e : R3.Cong 1 (y^2) (-1) := by
      rw [h]
      have p := (g.cube_plus (by decide) 3).mono (by decide : (1:ℤ)≤2)
      apply (p.add (c.mono (by decide))).trans
      rw [Place.Cong,show (1:M)+1- -1=3 by ring]
      exact v3.g.mono (by decide)
    exact (C6_neg (sq_unit (e.unit R3.u1.neg (by decide))) e).elim
  · exact (nonsing h fx fy g).elim

end Next672.K6
#print axioms Next672.K6.Eeq.integral
