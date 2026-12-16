import Next672.KSigns
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 10000
namespace Next672.K6
open NumberField Module
open scoped NumberField nonZeroDivisors

variable {x : M}
lemma regρ (P : Place) : P.Reg ρ := P.reg L
lemma regθ (P : Place) : P.Reg θ := P.reg G
lemma regζ (P : Place) : P.Reg ζ := P.reg Z
lemma regε (P : Place) : P.Reg ε := P.reg E
lemma regf (P : Place) : P.Reg f := P.reg F
lemma regp (P : Place) : P.Reg p₀ := P.reg p
lemma regq (P : Place) : P.Reg π₁ := P.reg q
lemma regr (P : Place) : P.Reg π₂ := P.reg r
lemma unitf (P : Place) : P.U f := P.u_of_unit f_unit
lemma unitζ (P : Place) : P.U ζ := by
  rcases (regζ P).cases with a|a
  · have h:=a.pow 3
    rw [ζ3] at h
    exact (P.u1.not_g (h.mono (by decide))).elim
  · exact a
lemma unitε (P : Place) : P.U ε := by
  rcases (regε P).cases with a|a
  · have h:= a.mul_reg (show P.Reg (bar ε) from P.reg (cO E))
    rw [norm_eps] at h
    exact (P.u1.not_g h).elim
  · exact a
theorem ζne : ζ≠0 := (unitζ R3).ne
theorem εne : ε≠0 := (unitε R3).ne
theorem fne : f≠0 := (unitf R3).ne
theorem p₀ne : p₀≠0 := inc_nz primep.ne_zero
theorem π₁ne : π₁≠0 := inc_nz primeq.ne_zero
theorem π₂ne : π₂≠0 := inc_nz primer.ne_zero
theorem normζ : ζ*bar ζ=1 := by rw [barζ];linear_combination -ζ2
theorem barζsq : bar ζ=ζ^2 := by rw [barζ];linear_combination -ζ2
theorem barF : F=cO F := by apply inc_inj;simp

lemma ζ3c : R3.Cong 3 ζ 1 := by
  have h : R3.G (w-3) 3 := (vr.g.pow' 3 (by decide)).sub (v3.g.mono (by decide))
  rw [Place.Cong,show ζ-1=(w-3)/2 by unfold ζ;ring]
  exact h.div_u u2
lemma f3v : R3.V (f-1) 4 := by
  rw [show f-1=θ^2-3 by unfold f;ring]
  exact ((vθ.pow 2).congr (show ↑(2:ℕ)*(2:ℤ)=4 by decide)).sub v3.g (by decide)
lemma p3v : R3.V (-p₀-1) 2 := by
  rw [show -p₀-1= -θ by unfold p₀;ring];exact vθ.neg
lemma ε3c : R3.Cong 2 ε (1+ρ) := by
  rw [Place.Cong,show ε-(1+ρ)=ζ-1+θ by unfold ε;ring]
  exact (ζ3c.g.mono (by decide)).add vθ.g
lemma ε3v : R3.V (ε-1) 1 := by
  rw [show ε-1=ρ+(ε-(1+ρ)) by ring]
  exact vr.add ε3c.g (by decide)
lemma pu3 : R3.U p₀ := by
  have h : R3.Cong 2 p₀ (-1) := by rw [Place.Cong,p₀,sub_neg_eq_add,sub_add_cancel];exact vθ.g
  exact h.unit R3.u1.neg (by decide)
lemma π₁3c : R3.Cong 2 π₁ (-1+ρ) := by
  rw [Place.Cong,show π₁-(-1+ρ)=ζ-1+3 by unfold π₁;ring]
  exact (ζ3c.g.mono (by decide)).add (v3.g.mono (by decide))
lemma π₂3c : R3.Cong 2 π₂ (-1-ρ) := by
  rw [Place.Cong,show π₂-(-1-ρ)= -(ζ-1) by unfold π₂;ring]
  exact ζ3c.g.neg.mono (by decide)
lemma qu3 : R3.U π₁ := π₁3c.unit (R3.u1.neg.addG vr.g (by decide)) (by decide)
lemma ru3 : R3.U π₂ := by rw [←barπ₁];exact qu3.bar st3

def H := -(π₁^2*π₂)
lemma barH : bar H= -(π₂^2*π₁) := by simp [H]
lemma Hu3 : R3.U H := ((qu3.pow 2).mul ru3).neg
lemma H3c : R3.Cong 2 H (1-ρ) := by
  have h := (π₁3c.pow (regq _) (R3.r1.neg.add (regρ _)) 2).mul π₂3c
    ((R3.r1.neg.add (regρ _)).pow _) (regr _)
  apply h.neg.trans
  rw [Place.Cong,show -((-1+ρ)^2*(-1-ρ))-(1-ρ) =ρ^2*(ρ-1) by ring]
  exact (vr.g.pow' 2 (by decide)).mul_reg ((regρ _).sub R3.r1)
lemma εH : R3.Cong 2 (ε*H) 1 := by
  apply (ε3c.mul H3c (R3.r1.add (regρ _)) Hu3.reg).trans
  rw [Place.Cong,show (1+ρ)*(1-ρ)-1= -(ρ^2) by ring]
  exact (vr.g.pow' 2 (by decide)).neg

end Next672.K6
#print axioms Next672.K6.εH
