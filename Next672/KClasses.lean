import Next672.KShape
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 10000
namespace Next672.K6
open NumberField Module
open scoped NumberField nonZeroDivisors

variable {x y : M}
theorem Cb.sig6 (h : Cb x y) (hx : Sign 6 x) (hy : R3.U y)
    (fx : K6.bar x=x) (fy : K6.bar y=y) : Sign 6 y := by
  have a := hx.unit (by decide)
  have v := h.fixed a.ne fx fy
  obtain ⟨u,hu,gu,e⟩ := v
  have f := R3.val hu
  have c := a.v.unq (e.symm ▸ hy.v.mul (f.pow 3))
  have d : R3.ord u=0 := by norm_num at c;omega
  rw [d] at f
  rw [e] at hx
  exact hx.dropR (sign_cube (Place.U.of_v f) gu) (by decide)

lemma nofirst_p (j k : Fin 3)
    (h : Sign 6 (f^j.val*(-p₀)^k.val)) : k=0 := by
  have a : R3.Cong 4 f 1 := f3v.g
  have z := (h.mono (by decide : (3:ℤ)≤6)).drop
    (Or.inl ((a.cube_plus (by decide) j.val).mono (by decide : (3:ℤ)≤4))) (by decide)
  have c : R3.Cong 2 (-p₀) 1 := p3v.g
  have u := z.yes ((c.cube_plus (by decide) k.val).mono (by decide)) (by decide)
  exact separate3 p3v (by decide) (by decide : (2:ℤ)<3) k 0 (by simpa using u)

lemma nofirst_f (j : Fin 3) (h : Sign 6 (f^j.val)) : j=0 := by
  have a : R3.Cong 4 f 1 := f3v.g
  have u := h.yes ((a.cube_plus (by decide) j.val).mono (by decide)) (by decide)
  exact separate3 f3v (by decide) (by decide : (4:ℤ)<6) j 0 (by simpa using u)

lemma first_reps (h : First x) (hx : Sign 6 x) (fx : bar x=x) :
    ∃ i : Fin 3, Cb x (2^i.val) := by
  obtain ⟨i,j,k,e⟩ := h.reps u2.ne fne (neg_ne_zero.mpr p₀ne)
  have u := ((u2.pow i.val).mul ((unitf R3).pow j.val)).mul (pu3.neg.pow k.val)
  have g := e.sig6 hx u fx (by simp [map_ofNat])
  rw [mul_assoc] at g
  have a : Sign 6 2 := .inr (by rw [Place.Cong,show (2:M)- -1=3 by ring];exact v3.g)
  have s := g.drop (a.pow (by decide) _) (by decide)
  have z := nofirst_p _ _ s
  subst k
  simp at s
  have w := nofirst_f _ s
  subst j
  exact ⟨i,by simpa using e⟩

def delta : M := ζ*ε*H
lemma delta_ne : delta≠0 := mul_ne_zero (mul_ne_zero ζne εne) Hu3.ne

lemma dual_equalEK (i j k : Fin 3) (g : R3.Cong 2 (ζ^i.val*ε^j.val*H^k.val) 1) : j=k := by
  have a := (ζ3c.cube_plus (by decide) i.val).mono (by decide : (2:ℤ)≤3)
  have c := a.right ((unitε R3).pow j.val).reg
  rw [one_mul] at c
  have b := (c.right (Hu3.pow k.val).reg).symm.trans g
  have d := εH.cube_plus (by decide) k.val
  rw [mul_pow] at d
  exact separate3 ε3v (by decide) (by decide : (1:ℤ)<2) j k
    ((b.trans d.symm).mul_cancel (Hu3.pow _))

lemma dual_equalIJ (i j : Fin 3) (g : R2.Cong 1 (ζ^i.val*ε^j.val*H^j.val) 1) : i=j := by
  have a := e2c.pow (regε _) (regζ _) j.val
  have b := H2c.pow Hu2.reg (regζ _) j.val
  have c := (a.left ((regζ _).pow i.val)).mul b
    (((regζ _).pow _).mul ((regζ _).pow _)) (Hu2.reg.pow _)
  have d : ζ^j.val*ζ^j.val*ζ^j.val=1 := by
    rw [show ζ^j.val*ζ^j.val*ζ^j.val=(ζ^3)^j.val by ring,ζ3,one_pow]
  have t := c.symm.trans g
  have k := t.trans (show R2.Cong 1 1 (ζ^j.val*ζ^j.val*ζ^j.val) by rw [d];exact .refl ..)
  exact zeta_sep i j ((k.mul_cancel ((unitζ _).pow _)).mul_cancel ((unitζ _).pow _))

lemma dual_reps (h : Dual x) (h₃ : R3.Cong 2 x 1) (h₂ : R2.Cong 1 x 1) :
    ∃ i : Fin 3, Cb x (delta^i.val) := by
  obtain ⟨i,j,k,e⟩ := h.reps ζne εne Hu3.ne
  have g := e.same_p (h₂.unit R2.u1 (by decide))
    ((((unitζ _).pow _).mul ((unitε _).pow _)).mul (Hu2.pow _))
  have a : R3.Cong 1 ε 1 := ε3v.g
  have b : R3.Cong 1 H 1 := (H3c.mono (by decide)).trans (by
    rw [Place.Cong,show (1:M)-ρ-1= -ρ by ring];exact vr.g.neg)
  have c := (((ζ3c.mono (by decide : (1:ℤ)≤3)).cube_plus (by decide) i.val).mul_one
    (a.cube_plus (by decide) j.val) (by decide)).mul_one (b.cube_plus (by decide) k.val) (by decide)
  have p := e.same2 (h₃.unit R3.u1 (by decide)) (c.unit R3.u1 (by decide))
    ((h₃.mono (by decide)).trans c.symm)
  have jk := dual_equalEK _ _ _ (p.symm.trans h₃)
  subst k
  have ij := dual_equalIJ _ _ (g.symm.trans h₂)
  subst j
  exact ⟨i,by simpa only [delta,mul_pow] using e⟩

end Next672.K6
#print axioms Next672.K6.first_reps
#print axioms Next672.K6.dual_reps
