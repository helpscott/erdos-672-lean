import Next672.KDigits
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 10000
namespace Next672.K6
open NumberField Module
open scoped NumberField nonZeroDivisors
variable {U V a b x y z : M}

lemma fixed_cube_inj (fx : bar x=x) (fy : bar y=y) (ny : y≠0) (e : x^3=y^3) : x=y := by
  have h : (x-y)*(x^2+x*y+y^2)=0 := by linear_combination e
  rcases mul_eq_zero.mp h with p|p
  · exact sub_eq_zero.mp p
  have f : bar ((2*x+y)/y)=(2*x+y)/y := by simp [map_ofNat,fx,fy]
  have g : ((2*x+y)/y)^2= -3 := by field_simp;linear_combination 4*p
  exact (by decide : ¬(4:ℤ)∣6) (square_four f (by rw [g];exact v3.neg)) |>.elim

structure RootPair (U a b : M) : Prop where
  fa : bar a=a
  fb : bar b=b
  norm : a^2+3*b^2=U
  im : (b-1)*U=4*b^3-3

lemma Deq.pair (h : Deq U V) (hn : U≠0) (fu : bar U=U) (fv : bar V=V)
    (c : Cb (be U V) 1) : ∃ a b, RootPair U a b := by
  obtain ⟨z,_,e⟩ := c
  rw [one_mul] at e
  have n : z*bar z=U := by
    apply fixed_cube_inj (by simp [mul_comm]) fu hn
    rw [mul_pow,←map_pow,←e,h.product fu fv]
  let a:=(z+bar z)/2
  let b:=(z-bar z)/(2*w)
  have fa : bar a=a := by simp [a,map_ofNat];ring
  have fb : bar b=b := by simp [b,map_ofNat];ring
  have sz : z=a+w*b := by unfold a b;have := wne;field_simp;ring
  have bs : bar z=a-w*b := by
    rw [sz,map_add,fa,map_mul,barw,fb];ring
  have rn : a^2+3*b^2=U := by
    rw [bs,sz] at n
    linear_combination n+b^2*w2
  have eq : V+w*(3*U-9)=(a^3-9*a*b^2)+w*(3*a^2*b-3*b^3) := by
    change be U V=_
    rw [e,sz]
    linear_combination (3*a*b^2+w*b^3)*w2
  have p := im_recover fv (by simp [fu,map_ofNat]) (by simp [fa,fb,map_ofNat])
    (by simp [fa,fb,map_ofNat]) eq
  exact ⟨a,b,fa,fb,rn,by linear_combination -p/3-b*rn⟩

namespace RootPair
lemma ne (h : RootPair U a b) : b-1≠0 := by
  intro e;have g:=h.im;rw [sub_eq_zero.mp e] at g;norm_num at g

lemma neg (h : RootPair U a b) : RootPair U (-a) b :=
  ⟨by rw [map_neg,h.fa],h.fb,by simpa using h.norm,h.im⟩

lemma turn (h : RootPair U a b) : RootPair U ((-a-3*b)/2) ((a-b)/2) := by
  refine ⟨by simp [h.fa,h.fb,map_ofNat],by simp [h.fa,h.fb,map_ofNat],?_,?_⟩
  · linear_combination h.norm
  · linear_combination h.im-(a-3*b)*h.norm/2

def back (b : M) := 1/(b-1)
lemma nonzero (h : RootPair U a b) : back b≠0 := div_ne_zero one_ne_zero h.ne
lemma fixed (h : RootPair U a b) : bar (back b)=back b := by simp [back,h.fb]

lemma point (h : RootPair U a b) : Eeq (back b) (a*back b) := by
  have n := h.ne
  unfold Eeq back
  field_simp
  linear_combination h.im+(b-1)*h.norm

def Push (U X : M) := U*X^2=X^3+12*X^2+12*X+4

lemma push (h : RootPair U a b) : Push U (back b) := by
  have n := h.ne
  unfold Push back
  field_simp
  linear_combination h.im
end RootPair

end Next672.K6
#print axioms Next672.K6.Deq.pair
#print axioms Next672.K6.RootPair.turn
