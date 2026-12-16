import Next672.KSupport
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 10000
namespace Next672.K6
open NumberField Module
open scoped NumberField nonZeroDivisors

def Eeq (x y : M) := y^2=x^3+(3*x+1)^2
def Deq (x y : M) := y^2=x^3+(w*(3*x-9))^2
def al (x y : M) := y+(3*x+1)
def be (x y : M) := y+w*(3*x-9)

variable {P : Place} {x y A B z u v : M} {k n m : ℤ} {D : Prop}

lemma good_lesser (c : P.U 2) (a : P.Reg A) (b : P.U B)
    (s : P.V x k) (e : u-v=2*(A*x+B))
    (h : P.V u n) (g : P.V v m) (l : n<m) (p : n+m=3*k) : n=0 := by
  have d := h.sub g.g l
  rw [e] at d
  by_cases r : 0<k
  · have j := b.v.add' (a.mul_g s.g) r
    exact d.unq (j.Umul c)
  have z := (a.mul_g s.g).add (b.reg.g.mono (by omega))
  have o := d.le (c.reg.mul_g z)
  omega

lemma both_good (c : P.U 2) (a : P.Reg A) (b : P.U B) (hx : x≠0)
    (e : u-v=2*(A*x+B)) (p : u*v=x^3) : Good P u := by
  have hn : u*v≠0 := by rw [p];exact pow_ne_zero _ hx
  have i := P.val (left_ne_zero_of_mul hn)
  have j := P.val (right_ne_zero_of_mul hn)
  have d := P.val hx
  have k := i.mul j
  rw [p] at k
  have eq : P.ord u + P.ord v=3*P.ord x := k.unq (d.pow 3)
  unfold Good
  rcases lt_trichotomy (P.ord u) (P.ord v) with h|h|h
  · rw [good_lesser c a b d e i j h eq];exact dvd_zero _
  · omega
  · have r : v-u=2*((-A)*x+ -B) := by rw [←neg_sub,e];ring
    have z := good_lesser c a.neg b.neg d r j i h (by omega)
    omega

theorem outside (e : ¬Exc D P) : P.U 2 := by
  have h₀ : P.U p₀ := Place.u_inc (a:=p) (fun s => e (.inl s))
  have h₁ : P.U π₁ := Place.u_inc (a:=q) (fun s => e (.inr (.inl s)))
  have h₂ : P.U π₂ := Place.u_inc (a:=r) (fun s => e (.inr (.inr (.inl s))))
  have u := ((h₀.mul h₁).mul h₂).div (unitf P)
  rwa [two,mul_div_cancel_right₀ _ fne] at u

lemma Eeq.prod (h : Eeq x y) : al x y*(y-(3*x+1))=x^3 := by
  rw [al,←sq_sub_sq,h];ring
lemma Deq.prod (h : Deq x y) : be x y*(y-w*(3*x-9))=x^3 := by
  rw [be,←sq_sub_sq,h];ring
lemma Eeq.nz (h : Eeq x y) (hx : x≠0) : al x y≠0 :=
  left_ne_zero_of_mul (by rw [h.prod];exact pow_ne_zero _ hx : al x y*(y-(3*x+1))≠0)
lemma Deq.nz (h : Deq x y) (hx : x≠0) : be x y≠0 :=
  left_ne_zero_of_mul (by rw [h.prod];exact pow_ne_zero _ hx : be x y*(y-w*(3*x-9))≠0)

lemma Eeq.built (h : Eeq x y) (hx : x≠0) : Built False (al x y) := by
  apply build (h.nz hx)
  intro P d
  exact both_good (outside d) (A:=3) (by simpa using P.rn 3) P.u1 hx (by unfold al;ring) h.prod

lemma Deq.built (h : Deq x y) (hx : x≠0) : Built True (be x y) := by
  apply build (h.nz hx)
  intro P d
  have a : P.U ρ := Place.u_inc (a:=L) (fun s => d (.inr (.inr (.inr ⟨trivial,s⟩))))
  have b : P.U 3 := by simpa only [ρ6,neg_neg] using (a.pow 6).neg
  have c : P.U w := a.pow 3
  have g : P.U (-9*w) := by simpa [show (3:M)^2=9 by ring] using ((b.pow 2).neg.mul c)
  exact both_good (outside d) (A:=3*w) (b.mul c).reg g hx (by unfold be;ring) h.prod

end Next672.K6
#print axioms Next672.K6.Deq.built
#print axioms Next672.K6.Eeq.built
