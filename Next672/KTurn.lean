import Next672.KReturn
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 10000
namespace Next672.K6
open NumberField Module
open scoped NumberField nonZeroDivisors

namespace RootPair
variable {U V x y a b : M} {d : ℤ}

lemma choose (h : RootPair U a b) (l : R3.G (back b) 2) (e : R3.Cong 6 (a*back b) 1) :
    ¬R3.Reg (back ((a-b)/2)) := by
  let X:=back b
  have nz : X≠0 := h.nonzero
  have s : X*b=X+1 := by unfold X back;have n:=h.ne;field_simp;ring
  have u : R3.U (al X (a*X)) := by
    have g : R3.Cong 6 (al X (a*X)) (1+1) :=
      e.add (Place.Cong.addG (v3.g.mul_reg (l.reg (by decide))) 1)
    rw [show (1:M)+1=2 by ring] at g
    exact g.unit u2 (by decide)
  have p : ((a-b)/2-1)*(2*al X (a*X))=X^2 := by
    apply mul_right_cancel₀ nz
    have r : al X (a*X)*(a*X-(3*X+1))=X^3 := h.point.prod
    linear_combination r-al X (a*X)*s
  have f : R3.G ((a-b)/2-1) 1 := by
    have v := u2.mul u
    have q := (l.pow' 2 (by decide : (1:ℤ)≤↑(2:ℕ)*2)).div_u v
    change R3.G (X^2/(2*al X (a*X))) 1 at q
    rwa [←p,mul_div_cancel_right₀ _ v.ne] at q
  intro t
  have j := f.mul_reg t
  rw [back,mul_one_div,div_self h.turn.ne] at j
  exact R3.u1.not_g j

theorem outer (h : RootPair U a b) :
    ∃ X Y d, Deep X Y d ∧ Push U X := by
  suffices g : ∃ A B, RootPair U A B ∧ ¬R3.Reg (back B) by
    obtain ⟨A,B,t,r⟩ := g
    have f : bar (A*back B)=A*back B := by rw [map_mul,t.fa,t.fixed]
    obtain ⟨d,hd,vx,vy⟩ := t.point.outside t.fixed f r
    exact ⟨_,_,d,⟨t.point,t.fixed,f,hd,vx,vy⟩,t.push⟩
  by_cases l : R3.Reg (back b)
  · have f : bar (a*back b)=a*back b := by rw [map_mul,h.fa,h.fixed]
    obtain ⟨u,v⟩ := h.point.integral h.fixed f l
    rcases v with q|q
    · exact ⟨_,_,h.turn,h.choose u q⟩
    · exact ⟨_,_,h.neg.turn,h.neg.choose u (by simpa using q.neg)⟩
  exact ⟨_,_,h,l⟩

lemma v12 : R3.V 12 6 := by rw [show (12:M)=3*4 by ring];exact v3.mulU u4
lemma Push.compare (h : Deep x y d) (g : Push U x) :
    R3.V U (-4*d) ∧ R3.Cong 4 (U/θ^(2*(-d))) (normX x d) := by
  have l := h.pos
  have e : (U-x)*x^2=12*x^2+12*x+4 := by unfold Push at g;linear_combination g
  have f : R3.G ((U-x)*x^2) (-12*d+4) := by
    rw [e]
    exact ((v12.g.mul' (h.vx.g.pow 2) (by norm_num;omega)).add
      (v12.g.mul' h.vx.g (by omega))).add (u4.reg.g.mono (by omega))
  have c : R3.Cong (-4*d+4) U x := by
    have a := f.div' (h.vx.pow 2) (by norm_num;omega :
      -4*d+4≤ -12*d+4-↑(2:ℕ)*(-4*d))
    rwa [mul_div_cancel_right₀ _ (pow_ne_zero _ h.nx)] at a
  refine ⟨c.val h.vx (by omega),?_⟩
  have j := c.g.mul' (zθ (2*d)).g (by omega : (4:ℤ)≤ -4*d+4+2*(2*d))
  rw [sub_mul] at j
  rw [mul_neg,zpow_neg,div_inv_eq_mul]
  exact j

end RootPair
end Next672.K6
#print axioms Next672.K6.RootPair.outer
#print axioms Next672.K6.RootPair.Push.compare
