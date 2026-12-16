import Next672.KCong
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 10000
namespace Next672.K6
open NumberField Module
open scoped NumberField nonZeroDivisors
open Ideal
namespace Place
variable {P : Place} {x y : M} {n : ℤ}

lemma U.respow (h : P.U x) (s : absNorm (sp P.gen)=3 ∨ absNorm (sp P.gen)=4) :
    P.Cong 1 (x^(absNorm (sp P.gen)-1)) 1 := by
  obtain ⟨a,b,ha,hb,rfl⟩ := h
  let I := sp P.gen
  let _ : I.IsMaximal := max_small s
  let _ := Ideal.Quotient.field I
  have hf : Finite (O ⧸ I) := (absNorm_ne_zero_iff I).mp (by unfold I;omega)
  let _ := Fintype.ofFinite (O ⧸ I)
  have cnt : Fintype.card (O ⧸ I)=absNorm I := by rw [←Nat.card_eq_fintype_card];rfl
  have arg (x : O) (hx : ¬P.gen∣x) : P.Cong 1 ((inc x)^(absNorm I-1)) 1 := by
    have nz : Ideal.Quotient.mk I x≠0 :=
      fun e => hx (mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp e))
    have eq := FiniteField.pow_card_sub_one_eq_one (Ideal.Quotient.mk I x) nz
    rw [cnt,←map_pow,←map_one (Ideal.Quotient.mk I),Ideal.Quotient.eq] at eq
    rw [←map_pow,←map_one inc,Cong.inc]
    exact mem_span_singleton.mp eq
  rw [div_pow,Cong,div_sub_one (pow_ne_zero _ (nd hb))]
  exact ((arg a ha).trans (arg b hb).symm).g.div_u (U.of_v (by
    simpa using (u_inc hb).v.pow (absNorm I-1)))

lemma Reg.cases (h : P.Reg x) : P.G x 1 ∨ P.U x := by
  by_cases k : P.G x 1
  · exact .inl k
  · exact .inr (U.of_v (exact_of h.g k))

lemma product (h : P.G (x*y) 1) (a : P.Reg x) (b : P.Reg y) :
    P.G x 1 ∨ P.G y 1 := by
  rcases a.cases with e|e
  · exact .inl e
  rcases b.cases with f|f
  · exact .inr f
  exact ((e.mul f).not_g h).elim
lemma V.even_of_fixed {x : M} {n : ℤ} (h : R3.V x n) (fix : K6.bar x=x)
    (triv : ∀ z, R3.U z → R3.Cong 1 (K6.bar z) z) : Even n := by
  rcases Int.even_or_odd n with g|g
  · exact g
  obtain ⟨u,z,rfl⟩ := h
  have gn : (-ρ)^n= -(ρ^n) := g.neg_zpow ρ
  rw [map_mul,map_zpow₀,rt3,barρ,gn,neg_mul,←mul_neg] at fix
  have l := mul_left_cancel₀ (zpow_ne_zero _ ρne) fix
  have m := (triv u z).g
  rw [neg_eq_iff_eq_neg.mp l,show -u-u= -(2*u) by ring] at m
  exact ((u2.mul z).neg.not_g m).elim

end Place

variable {x y : M} {n : ℤ}

theorem sign3 (h : R3.U x) : R3.Cong 1 x 1 ∨ R3.Cong 1 x (-1) := by
  have j := h.respow (.inl nL)
  change R3.Cong 1 (x^(Ideal.absNorm (sp L)-1)) 1 at j
  rw [nL,show 3-1=2 from rfl,Place.Cong,show x^2-1=(x-1)*(x- -1) by ring] at j
  exact Place.product j (h.reg.sub R3.r1) (h.reg.sub R3.r1.neg)

theorem ue3 (h : R3.U x) : R3.Cong 1 (bar x) x := by
  rcases sign3 h with e|e
  · exact (show R3.Cong 1 (bar x) 1 by simpa using e.bar st3).trans e.symm
  · exact (show R3.Cong 1 (bar x) (-1) by simpa using e.bar st3).trans e.symm

theorem even_fixed (h : R3.V x n) (fix : bar x=x) : Even n :=
  h.even_of_fixed fix (fun _ => ue3)

theorem raise_fixed (h : R3.G x n) (fix : bar x=x) (odd : Odd n) :
    R3.G x (n+1) := by
  by_cases j : R3.G x (n+1)
  · exact j
  obtain ⟨y,hy⟩ := even_fixed (Place.exact_of h j) fix
  obtain ⟨z,hz⟩ := odd
  omega

theorem sign_fixed (h : R3.U x) (fix : bar x=x) :
    R3.Cong 2 x 1 ∨ R3.Cong 2 x (-1) := by
  rcases sign3 h with e|e
  · exact .inl (raise_fixed e.g (by rw [map_sub,fix,map_one]) (by decide))
  · exact .inr (raise_fixed e.g (by rw [map_sub,fix,map_neg,map_one]) (by decide))

theorem c3_high (h : R3.Cong 2 x y) (hy : R3.Reg y) : R3.Cong 6 (x^3) (y^3) := by
  rw [Place.Cong,show x^3-y^3=(x-y)^3+3*((x-y)*x*y) by ring]
  exact (h.g.pow' 3 (by norm_num)).add (v3.g.mul_reg
    (((h.g.reg (by decide)).mul (h.reg (by decide) hy)).mul hy))

theorem sign_cube (h : R3.U x) (fix : bar x=x) :
    R3.Cong 6 (x^3) 1 ∨ R3.Cong 6 (x^3) (-1) := by
  rcases sign_fixed h fix with e|e
  · exact .inl (by simpa using c3_high e R3.r1)
  · exact .inr (by simpa [show (-1:M)^3= -1 by ring] using c3_high e R3.r1.neg)

theorem sign_cubeM (h : R3.U x) :
    R3.Cong 2 (x^3) 1 ∨ R3.Cong 2 (x^3) (-1) := by
  have aux {y} (h : R3.Cong 1 x y) (hy : R3.Reg y) : R3.Cong 2 (x^3) (y^3) := by
    rw [Place.Cong,show x^3-y^3=(x-y)^3+3*((x-y)*x*y) by ring]
    exact (h.g.pow' 3 (by norm_num)).add ((v3.g.mul_reg
      (((h.g.reg (by decide)).mul (h.reg (by decide) hy)).mul hy)).mono (by decide))
  rcases sign3 h with e|e
  · exact .inl (by simpa using aux e R3.r1)
  · exact .inr (by simpa [show (-1:M)^3= -1 by ring] using aux e R3.r1.neg)

theorem cube2 (h : R2.U x) : R2.Cong 1 (x^3) 1 := by
  have j := h.respow (.inr np)
  change R2.Cong 1 (x^(Ideal.absNorm (sp p)-1)) 1 at j
  rwa [np] at j

end Next672.K6
#print axioms Next672.K6.even_fixed
#print axioms Next672.K6.cube2
