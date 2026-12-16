import Next672.KImag
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 10000
namespace Next672.K6
open NumberField Module
open scoped NumberField nonZeroDivisors
variable {v I x y u B T z : M}

lemma Tiny.reg (h : Tiny x) : R3.Reg x := by
  rcases h with rfl|rfl|rfl
  · exact R3.r0
  · exact R3.r1
  · exact R3.r1.neg
lemma Tiny.zero (h : Tiny x) (d : R3.G x 1) : x=0 := by
  rcases h with rfl|rfl|rfl
  · rfl
  · exact (R3.u1.not_g d).elim
  · exact (R3.u1.neg.not_g d).elim
lemma Tiny.neg (h : Tiny x) (d : R3.Cong 1 x (-1)) : x= -1 := by
  rcases h with rfl|rfl|rfl
  · exact (R3.u1.not_g (by simpa [Place.Cong] using d)).elim
  · have g := d.g
    rw [show (1:M)- -1=2 by ring] at g
    exact (u2.not_g g).elim
  · rfl
lemma Tiny.sign (h : Tiny x) (d : x≠0) : x=1 ∨ x= -1 := Or.resolve_left h d

lemma cb_alt (hu : u≠0)
    (e : (v+w*I)*(v-w*I)=u^3)
    (g : ∃ i : Fin 3,Cb (v+w*I) (delta^i.val)) :
    Cb (v+w*I) 1 ∨ Cb (v+w*I) delta ∨ Cb (-v+w*I) delta := by
  obtain ⟨i,h⟩ := g
  fin_cases i
  · exact .inl (by simpa using h)
  · exact .inr (.inl (by simpa using h))
  · change Cb (v+w*I) (delta^2) at h
    have p : Cb ((v-w*I)*delta^2) (delta*delta^2) := by
      apply ((h.symm.left (v-w*I))).trans
      rw [mul_comm (v-w*I),e,←pow_succ']
      exact (Cb.cube hu).trans (Cb.cube delta_ne).symm
    have b := (p.cancel (pow_ne_zero _ delta_ne)).neg
    rw [show -(v-w*I)= -v+w*I by ring] at b
    exact .inr (.inr b)

lemma read_delta (hv : bar v=v) (hi : bar I=I)
    (nz : R3.U (v+w*I)) (g : Cb (v+w*I) delta) :
    ∃ B T, Tiny B ∧ Tiny T ∧ R3.Cong 6 I (B*(1-θ^2)+T*θ) ∧ T≠0 := by
  obtain ⟨z,hz,e⟩ := g.rep nz.v delta_u.v
  rw [delta_eq] at e
  obtain ⟨A,B,a,b,r⟩ := im_class hv hi dr_f di_f dr_c di_c (regθ R3).neg hz e
  rw [show -θ*A= -A*θ by ring] at r
  exact ⟨B,-A,b,by rcases a with rfl|rfl <;> simp [Tiny],r,
    by rcases a with rfl|rfl <;> norm_num⟩

theorem digits (hv : bar v=v) (hi : bar I=I) (hu : R3.U u)
    (e : (v+w*I)*(v-w*I)=u^3)
    (g : ∃ i : Fin 3,Cb (v+w*I) (delta^i.val)) (nz : R3.U (v+w*I)) :
    ∃ B T, Tiny B ∧ Tiny T ∧ R3.Cong 6 I (B*(1-θ^2)+T*θ) ∧ (T=0 → Cb (v+w*I) 1) := by
  rcases cb_alt hu.ne e g with d|d|d
  · obtain ⟨z,hz,r⟩ := d.rep nz.v R3.u1.v
    rw [show (1:M)=1+w*0 by ring] at r
    obtain ⟨A,B,_,b,f⟩ := im_class hv hi (map_one _) (map_zero _) (.refl ..)
      (.refl ..) R3.r0 hz r
    exact ⟨B,0,b,.inl rfl,by simpa using f,fun _ => d⟩
  · obtain ⟨B,T,b,t,r,n⟩ := read_delta hv hi nz d
    exact ⟨_,_,b,t,r,fun z => (n z).elim⟩
  · have k : R3.U (-v+w*I) := by
      convert (nz.bar st3).neg using 1
      rw [map_add,map_mul,hv,barw,hi];ring
    obtain ⟨B,T,b,t,r,n⟩ := read_delta (by rw [map_neg,hv]) hi k d
    exact ⟨_,_,b,t,r,fun z => (n z).elim⟩

lemma read_base (hB : Tiny B) (hT : Tiny T)
    (e : R3.Cong 6 I (B*(1-θ^2)+T*θ)) : R3.Cong 1 I B := by
  apply (e.mono (by decide)).trans
  rw [Place.Cong,show B*(1-θ^2)+T*θ-B=T*θ-B*θ^2 by ring]
  exact ((hT.reg.mul_g vθ.g).mono (by decide)).sub (hB.reg.mul_g (vθ.g.pow' _ (by decide)))

lemma digits_high (hB : Tiny B) (hT : Tiny T) (e : R3.Cong 6 I (B*(1-θ^2)+T*θ))
    (g : R3.G I 4) : T=0 := by
  have b : B=0 := hB.zero (by
    have s := read_base hB hT e
    simpa using (g.mono (by decide : (1:ℤ)≤4)).sub s.g)
  rw [b,zero_mul,zero_add] at e
  apply hT.zero
  have a : R3.G (T*θ) 4 := by simpa using g.sub (e.g.mono (by decide))
  simpa [mul_div_cancel_right₀ _ θne] using a.div' vθ (by decide : (1:ℤ)≤4-2)

lemma digits_low (hB : Tiny B) (hT : Tiny T) (hu : R3.U u)
    (g : I=θ*u-1) (e : R3.Cong 6 I (B*(1-θ^2)+T*θ))
    (s : (v+w*I)*(v-w*I)=u^3) : R3.Cong 4 u (1+θ) := by
  have a : R3.Cong 1 I (-1) := by
    rw [g,Place.Cong,show θ*u-1- -1=θ*u by ring]
    exact (vθ.g.mul_reg hu.reg).mono (by decide : (1:ℤ)≤2)
  have b := hB.neg ((read_base hB hT e).symm.trans a)
  have r : R3.Cong 4 u (T+θ) := by
    have h := e.g
    rw [g,b,show θ*u-1-(-1*(1-θ^2)+T*θ)=(u-(T+θ))*θ by ring] at h
    have f := h.div' vθ (by decide : (4:ℤ)≤6-2)
    rwa [mul_div_cancel_right₀ _ θne] at f
  have y := (r.mono (by decide : (1:ℤ)≤4)).trans (Place.Cong.Gadd (vθ.g.mono (by decide)) T)
  have p : T≠0 := (y.symm.unit hu (by decide)).ne
  rcases hT.sign p with d|d
  · rwa [d] at r
  · rw [d] at y
    have u3 := y.pow hu.reg R3.r1.neg 3
    rw [show (-1:M)^3= -1 by ring] at u3
    have w1 : R3.Cong 1 (v^2) (u^3) := by
      rw [Place.Cong,←s,show v^2-(v+w*I)*(v-w*I)= -3*I^2 by linear_combination I^2*w2]
      exact (v3.neg.g.mul_reg ((a.reg (by decide) R3.r1.neg).pow _)).mono (by decide)
    have t := w1.trans u3
    exact (C6_neg (sq_unit (t.unit R3.u1.neg (by decide))) t).elim

end Next672.K6
#print axioms Next672.K6.digits
#print axioms Next672.K6.digits_low
