import Next672.KCube
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 10000
namespace Next672.K6
open NumberField Module
open scoped NumberField nonZeroDivisors

namespace Place
variable {P : Place} {x y z : M} {n m : ℤ}

lemma U.pow (h : P.U x) (k : ℕ) : P.U (x^k) :=
  U.of_v (by simpa using h.v.pow k)

lemma V.congr (h : P.V x n) (e : n=m) : P.V x m := by rwa [←e]
lemma V.mulU (h : P.V x n) (k : P.U y) : P.V (x*y) n := (h.mul k.v).congr (by omega)
lemma V.Umul (h : P.V x n) (k : P.U y) : P.V (y*x) n := (k.v.mul h).congr (by omega)
lemma V.divU (h : P.V x n) (k : P.U y) : P.V (x/y) n := (h.div k.v).congr (by omega)
lemma U.addG (h : P.U x) (g : P.G y n) (l : 0<n) : P.U (x+y) :=
  U.of_v (h.v.add g l)

lemma Cong.cube_plus (h : P.Cong n x 1) (l : 0≤n) (k : ℕ) : P.Cong n (x^k) 1 := by
  simpa using h.pow (h.reg l P.r1) P.r1 k
lemma Cong.mul_one (h : P.Cong n x 1) (k : P.Cong n y 1) (l : 0≤n) :
    P.Cong n (x*y) 1 := by simpa using h.mul k P.r1 (k.reg l P.r1)
lemma Cong.mul_cancel (h : P.Cong n (x*z) (y*z)) (k : P.U z) : P.Cong n x y := by
  have g := h.right k.inv.reg
  rwa [mul_inv_cancel_right₀ k.ne,mul_inv_cancel_right₀ k.ne] at g
lemma Cong.mul_cancel' (h : P.Cong n (z*x) (z*y)) (k : P.U z) : P.Cong n x y := by
  rw [mul_comm z x,mul_comm z y] at h;exact h.mul_cancel k
lemma Cong.separate (hx : ¬P.Cong n x 1) (hh : ¬P.Cong n (x^2) 1) (u : P.U x)
    (i j : Fin 3) (h : P.Cong n (x^i.val) (x^j.val)) : i=j := by
  have f : ¬P.Cong n (x^2) x := by
    intro t
    exact hx ((show P.Cong n (x*x) (1*x) by simpa [sq] using t).mul_cancel u)
  fin_cases i <;> fin_cases j <;> try rfl
  · exact (hx (by simpa using h.symm)).elim
  · exact (hh (by simpa using h.symm)).elim
  · exact (hx (by simpa using h)).elim
  · exact (f (by simpa using h.symm)).elim
  · exact (hh (by simpa using h)).elim
  · exact (f (by simpa using h)).elim

end Place

variable {x y z : M} {m n : ℤ}

def Sign (n : ℤ) (x : M) := R3.Cong n x 1 ∨ R3.Cong n x (-1)
namespace Sign
lemma one (n : ℤ) : Sign n 1 := .inl (.refl ..)
lemma mul (h : Sign n x) (g : Sign n y) (l : 0≤n) : Sign n (x*y) := by
  rcases h with h|h <;> rcases g with g|g
  · exact .inl (h.mul_one g l)
  · exact .inr (by simpa using h.mul g R3.r1 (g.reg l R3.r1.neg))
  · exact .inr (by simpa using h.mul g R3.r1.neg (g.reg l R3.r1))
  · exact .inl (by simpa using h.mul g R3.r1.neg (g.reg l R3.r1.neg))
lemma pow (h : Sign n x) (l : 0≤n) (k : ℕ) : Sign n (x^k) := by
  induction k with
  | zero => rw [pow_zero]; exact one n
  | succ k ih => rw [pow_succ];exact ih.mul h l
lemma neg (h : Sign n x) : Sign n (-x) := by
  rcases h with h|h
  · exact .inr h.neg
  · exact .inl (by simpa using h.neg)
lemma mono (h : Sign n x) (e : m≤n) : Sign m x := h.imp (fun a => a.mono e) (fun a => a.mono e)
lemma unit (h : Sign n x) (e : 0<n) : R3.U x := by
  rcases h with h|h
  · exact h.unit R3.u1 e
  · exact h.unit R3.u1.neg e
lemma inv (h : Sign n x) (e : 0<n) : Sign n x⁻¹ := by
  have a := h.unit e
  rcases h with h|h
  · exact .inl (by simpa using h.inv a R3.u1)
  · exact .inr (by simpa only [show (-1:M)⁻¹= -1 by norm_num] using h.inv a R3.u1.neg)
lemma drop (h : Sign n (x*y)) (g : Sign n x) (e : 0<n) : Sign n y := by
  have a := (g.inv e).mul h e.le
  rwa [inv_mul_cancel_left₀ (g.unit e).ne] at a
lemma dropR (h : Sign n (x*y)) (g : Sign n y) (e : 0<n) : Sign n x := by
  rw [mul_comm] at h;exact h.drop g e
lemma yes (h : Sign n x) (g : R3.Cong 1 x 1) (l : 0<n) : R3.Cong n x 1 := by
  rcases h with h|h
  · exact h
  · have f := (g.symm.trans (h.mono l)).g
    rw [show (1:M)- -1=2 by ring] at f;exact (u2.not_g f).elim
lemma of_cong (h : Sign n x) (g : R3.Cong n x y) : Sign n y :=
  h.imp (fun k => g.symm.trans k) (fun k => g.symm.trans k)
end Sign

lemma Cb.same2 (h : Cb x y) (hx : R3.U x) (hy : R3.U y)
    (g : R3.Cong 1 x y) : R3.Cong 2 x y := by
  obtain ⟨u,hu,e⟩ := h.rep hx.v hy.v
  have b : Sign 2 (u^3) := sign_cubeM hu
  have c := b.yes (by
    rw [e] at g
    exact (show R3.Cong 1 (y*u^3) (y*1) by simpa using g).mul_cancel' hy) (by decide)
  rw [e]
  simpa using c.left hy.reg

lemma Cb.same6 (h : Cb x y) (hx : R3.U x) (hy : R3.U y)
    (fx : K6.bar x=x) (fy : K6.bar y=y) (g : R3.Cong 1 x y) : R3.Cong 6 x y := by
  obtain ⟨u,hu,fu,e⟩ := h.fixed hx.ne fx fy
  have v := R3.val hu
  have t := hx.v.unq (e.symm ▸ hy.v.mul (v.pow 3))
  have z : R3.ord u=0 := by norm_num at t;omega
  rw [z] at v
  have b : Sign 6 (u^3) := sign_cube (Place.U.of_v v) fu
  have c := b.yes (by
    rw [e] at g
    exact (show R3.Cong 1 (y*u^3) (y*1) by simpa using g).mul_cancel' hy) (by decide)
  rw [e];simpa using c.left hy.reg

lemma Cb.same_p (h : Cb x y) (hx : R2.U x) (hy : R2.U y) : R2.Cong 1 x y := by
  obtain ⟨u,hu,e⟩ := h.rep hx.v hy.v
  rw [e];simpa using (cube2 hu).left hy.reg

lemma separate3 (h : R3.V (x-1) m) (l : 0<m) (j : m<n)
    (a b : Fin 3) (e : R3.Cong n (x^a.val) (x^b.val)) : a=b := by
  have u := (show R3.Cong m x 1 from h.g).unit R3.u1 l
  have c : R3.U (x+1) := by
    rw [show x+1=2+(x-1) by ring]
    exact u2.addG h.g l
  have v : R3.V (x^2-1) m := by rw [show x^2-1=(x-1)*(x+1) by ring];exact h.mulU c
  exact Place.Cong.separate (fun g => h.not_g (g.g.mono j)) (fun g => v.not_g (g.g.mono j)) u a b e
end Next672.K6
#print axioms Next672.K6.Cb.same6
#print axioms Next672.K6.separate3
