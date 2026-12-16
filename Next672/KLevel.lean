import Next672.KDigits
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 10000
namespace Next672.K6
open NumberField Module
open scoped NumberField nonZeroDivisors

variable {U V x y : M} {d k : ℤ}

theorem Deep.level (h : Deep x y d) : R3.Cong 4 (normX x d) (1+θ) ∨
    ∃ U V, U≠0 ∧ bar U=U ∧ bar V=V ∧ Deq U V ∧ R3.V U (4*(3-d)) ∧
      R3.Cong 4 (normX x d) (U/θ^(2*(3-d))) ∧ Cb (be U V) 1 := by
  obtain ⟨U,V,hn,fu,fv,g,t⟩ := h.lift
  obtain ⟨k,v,r⟩ := t.valuations hn fu fv st3
  have m := t.small fu fv v
  obtain ⟨e,lead⟩ := g.leading h v (by omega)
  let s:=3-d
  let z:=θ^s
  let u:=U/θ^(2*s)
  let b:=V/z^3
  let I:=(3*U-9)/z^3
  have nz : z≠0 := zθ_ne _
  have vz : R3.V z (2*s) := zθ _
  have hu : R3.U u := Place.U.of_v ((v.div (zθ (2*s))).congr (by unfold s;omega))
  have fb : bar b=b := by simp [b,z,fv]
  have fi : bar I=I := by simp [I,z,fu,map_ofNat]
  have a : b+w*I=be U V/z^3 := by unfold b I be;ring
  have ab : (b+w*I)*(b-w*I)=u^3 := by
    have p : θ^(2*s)=z^2 := by unfold z;rw [zθ_pow];congr 1;ring
    rw [a,show b-w*I=(V-w*(3*U-9))/z^3 by unfold b I;ring,div_mul_div_comm,
      t.prod,show u=U/z^2 by rw [←p],div_pow]
    ring
  have hb : R3.U (b+w*I) := by
    rw [a];exact Place.U.of_v ((r.div (vz.pow 3)).congr (by unfold s;norm_num;omega))
  have cb : Cb (b+w*I) (be U V) := by
    rw [a,div_eq_mul_inv,←inv_pow]
    exact Cb.drop (inv_ne_zero nz) _
  obtain ⟨i,bi⟩ := t.beta hn fu fv
  obtain ⟨B,T,hB,hT,j,f⟩ := digits fb fi hu ab ⟨i,cb.trans bi⟩ hb
  by_cases l : d=1
  · left
    refine lead.trans (digits_low hB hT hu ?_ j ab)
    have l' : s=2 := by unfold s;omega
    have p : z=θ^2 := by unfold z;rw [l'];norm_num
    have q : θ^(2*s)=θ^4 := by rw [l'];norm_num
    change I=θ*u-1
    unfold I u
    rw [p,q]
    have kn:=θne
    field_simp
    linear_combination (θ^3+3-U)*θ3
  · right
    have p := h.pos
    have l' : s≤1 := by unfold s;omega
    have g' : R3.G I 4 := by
      have f' : R3.G (3*U-9) (4+6*s) :=
        ((v3.g.mul v.g).mono (by unfold s;omega)).sub (v9.g.mono (by omega))
      exact f'.div' (vz.pow 3) (by norm_num;omega)
    exact ⟨U,V,hn,fu,fv,t,v.congr e,lead,cb.symm.trans (f (digits_high hB hT j g'))⟩

end Next672.K6
#print axioms Next672.K6.Deep.level
