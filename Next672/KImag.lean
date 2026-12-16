import Next672.KLift
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 10000
namespace Next672.K6
open NumberField Module
open scoped NumberField nonZeroDivisors

def dr := (-2:M)+3*(θ^2-θ)
def di := 2*θ-3
theorem delta_eq : delta=dr+w*di := by
  unfold delta dr di H π₁ π₂ ε ζ w θ
  linear_combination (ρ^9/32-ρ^8/16+ρ^7/4-13*ρ^6/32+3*ρ^5/4-ρ^4+
    31*ρ^3/32-15*ρ^2/16+21/32)*ρ6

theorem dr_c : R3.Cong 6 dr 1 := by
  rw [Place.Cong,show dr-1=3*(θ^2-θ-1) by unfold dr;ring]
  exact v3.g.mul_reg ((((regθ _).pow _).sub (regθ _)).sub R3.r1)
theorem di_c : R3.Cong 6 di (-θ) := by
  rw [Place.Cong,show di- -θ=3*(θ-1) by unfold di;ring]
  exact v3.g.mul_reg ((regθ _).sub R3.r1)
theorem dr_f : bar dr=dr := by simp [dr,map_ofNat]
theorem di_f : bar di=di := by simp [di,map_ofNat]
theorem delta_u : R3.U delta := ((unitζ _).mul (unitε _)).mul Hu3

variable {x y a b z c d u v I J : M}

theorem unit_split (h : R3.U z) : ∃ a b : M, R3.U a ∧ R3.Reg b ∧ bar a=a ∧ bar b=b ∧
    z=a+ρ*b := by
  let A:=(z+bar z)/2
  let B:=(z-bar z)/(2*ρ)
  have ca : R3.Cong 1 A z := by
    rw [Place.Cong,show A-z=(bar z-z)/2 by unfold A;ring]
    exact (ue3 h).g.div_u u2
  have rb : R3.Reg B := ((ue3 h).symm.g.div (vr.Umul u2)).reg (by decide)
  refine ⟨A,B,ca.unit h (by decide),rb,?_,?_,?_⟩
  · simp [A,map_ofNat];ring
  · simp [B,map_ofNat];ring
  · unfold A B
    have := ρne
    field_simp
    ring

def re3 (a b : M) := a^3-3*θ*a*b^2
def im3 (a b : M) := b^3-θ^2*a^2*b
lemma cube_split (a b : M) : (a+ρ*b)^3 = re3 a b + w * im3 a b := by
  unfold re3 im3 w θ
  linear_combination ρ*a^2*b*ρ6
lemma im_recover (fu : bar u=u) (fv : bar v=v) (fx : bar x=x) (fy : bar y=y)
    (e : u+w*v=x+w*y) : v=y := by
  have g := congrArg bar e
  simp only [map_add,map_mul,barw,fu,fv,fx,fy] at g
  apply mul_left_cancel₀ (mul_ne_zero (show (2:M)≠0 by norm_num) wne)
  linear_combination e-g
lemma cube_parts (fa : bar a=a) (fb : bar b=b) :
    bar (re3 a b)=re3 a b ∧ bar (im3 a b)=im3 a b := by
  simp [re3,im3,map_ofNat,fa,fb]

def Tiny (x : M) := x=0 ∨ x=1 ∨ x= -1

lemma re3_c (ha : R3.U a) (hb : R3.Reg b) (fa : bar a=a) :
    ∃ A : M, (A=1 ∨ A= -1) ∧ R3.Cong 6 (re3 a b) A := by
  have e : R3.Cong 6 (re3 a b) (a^3) := by
    rw [Place.Cong,re3,sub_right_comm,sub_self,zero_sub]
    exact (((v3.g.mul_reg (regθ _)).mul_reg ha.reg).mul_reg (hb.pow _)).neg
  rcases sign_cube ha fa with f|f
  · exact ⟨1,.inl rfl,e.trans f⟩
  · exact ⟨-1,.inr rfl,e.trans f⟩

lemma nearOne (ha : R3.U a) (fa : bar a=a) : R3.Cong 2 (a^2) 1 := by
  rcases sign_fixed ha fa with f|f
  · exact f.cube_plus (by decide) 2
  · simpa only [show (-1:M)^2=1 by ring] using f.pow ha.reg R3.r1.neg 2

lemma im3_c (ha : R3.U a) (hb : R3.Reg b) (fa : bar a=a) (fb : bar b=b) :
    ∃ B, Tiny B ∧ R3.Cong 6 (im3 a b) (B*(1-θ^2)) := by
  have choose : ∃ B, Tiny B ∧ R3.Cong 2 b B ∧ R3.Cong 6 (b^3) B := by
    rcases fixed_cases hb fb with h|h
    · exact ⟨0,.inl rfl,by simpa [Place.Cong] using h,
        by simpa [Place.Cong] using h.pow' 3 (by decide : (6:ℤ)≤↑(3:ℕ)*2)⟩
    rcases sign_fixed h fb with g|g
    · exact ⟨1,.inr (.inl rfl),g,by simpa using c3_high g R3.r1⟩
    · exact ⟨-1,.inr (.inr rfl),g,by
        simpa only [show (-1:M)^3= -1 by ring] using c3_high g R3.r1.neg⟩
  obtain ⟨B,hB,h,f⟩ := choose
  have j := (nearOne ha fa).mul h R3.r1 hb
  rw [one_mul] at j
  refine ⟨B,hB,?_⟩
  rw [Place.Cong,show im3 a b-B*(1-θ^2)=(b^3-B)-θ^2*(a^2*b-B) by unfold im3;ring]
  exact f.g.sub ((vθ.g.pow 2).mul' j.g (by decide))

lemma im_class (hv : bar v=v) (hi : bar I=I) (hc : bar c=c) (hd : bar d=d)
    (cd : R3.Cong 6 c 1) (dj : R3.Cong 6 d J) (rj : R3.Reg J)
    (hz : R3.U z) (e : v+w*I=(c+w*d)*z^3) :
    ∃ A B : M, (A=1 ∨ A= -1) ∧ Tiny B ∧ R3.Cong 6 I (B*(1-θ^2)+J*A) := by
  obtain ⟨a,b,ha,hb,fa,fb,rfl⟩ := unit_split hz
  rw [cube_split,show (c+w*d)*(re3 a b+w*im3 a b)=
      (c*re3 a b-3*d*im3 a b)+w*(c*im3 a b+d*re3 a b) by
        linear_combination (d*im3 a b)*w2] at e
  obtain ⟨fr,fi⟩ := cube_parts fa fb
  have k := im_recover hv hi (by simp [map_ofNat,hc,hd,fr,fi])
    (by simp [hc,hd,fr,fi]) e
  obtain ⟨A,g,l⟩ := re3_c ha hb fa
  obtain ⟨B,t,s⟩ := im3_c ha hb fa fb
  have ri : R3.Reg (im3 a b) :=
    (hb.pow 3).sub ((((regθ _).pow 2).mul (ha.reg.pow 2)).mul hb)
  have rr : R3.Reg (re3 a b) := (ha.reg.pow 3).sub
    ((((v3.g.reg (by decide)).mul (regθ _)).mul ha.reg).mul (hb.pow 2))
  refine ⟨_,_,g,t,?_⟩
  rw [k]
  simpa using (cd.mul s R3.r1 ri).add (dj.mul l rj rr)

end Next672.K6
#print axioms Next672.K6.im_class
