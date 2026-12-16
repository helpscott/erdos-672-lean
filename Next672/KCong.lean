import Next672.KLocal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 10000
namespace Next672.K6
open NumberField Module
open scoped NumberField nonZeroDivisors

def cO (a : O) : O := ⟨bar (inc a),(int_inc a).map (bar.restrictScalars ℤ)⟩
@[simp] lemma icO (a : O) : inc (cO a)=bar (inc a) := rfl
@[simp] lemma cO2 (a : O) : cO (cO a)=a := by apply inc_inj;simp

namespace Place
variable {P : Place} {a b : O} {x y u v : M} {n m : ℤ}

def Stable (P : Place) := bar P.t=P.t ∨ bar P.t= -P.t
lemma Stable.nd (h : P.Stable) (e : ¬P.gen∣a) : ¬P.gen∣cO a := by
  rintro ⟨z,hz⟩
  apply e
  have r := congrArg (fun q => bar (inc q)) hz
  change bar (inc (cO a))=bar (inc (P.gen*z)) at r
  rw [icO,invol,map_mul,map_mul] at r
  change inc a=bar P.t*bar (inc z) at r
  rcases h with g|g
  · rw [g] at r;exact ⟨cO z,inc_inj (by rw [map_mul];exact r)⟩
  · rw [g] at r;exact ⟨-cO z,inc_inj (by rw [map_mul,map_neg,icO,r,t];ring)⟩
lemma Reg.bar (g : P.Reg x) (h : P.Stable) : P.Reg (K6.bar x) := by
  obtain ⟨a,b,d,rfl⟩ := g
  exact ⟨cO a,cO b,h.nd d,by rw [icO,icO,map_div₀]⟩
lemma U.bar (g : P.U x) (h : P.Stable) : P.U (K6.bar x) := by
  obtain ⟨a,b,d,e,rfl⟩ := g
  exact ⟨cO a,cO b,h.nd d,h.nd e,by rw [icO,icO,map_div₀]⟩

lemma V.zpow (h : P.V x n) (k : ℤ) : P.V (x^k) (k*n) := by
  cases k with
  | ofNat k =>
    change P.V (x^(k:ℤ)) (↑k*n)
    rw [zpow_natCast];exact h.pow k
  | negSucc k =>
    rw [zpow_negSucc,show Int.negSucc k= -((k+1:ℕ):ℤ) by omega,neg_mul]
    exact (h.pow _).inv
lemma Stable.vt (h : P.Stable) : P.V (bar P.t) 1 := by
  rcases h with h|h
  · rw [h];exact P.vt
  · rw [h];exact P.vt.neg
lemma G.bar (g : P.G x n) (h : P.Stable) : P.G (K6.bar x) n := by
  obtain ⟨z,hz,rfl⟩ := g
  rw [map_mul,map_zpow₀]
  exact ((h.vt.zpow n).g.mul_reg (hz.bar h)).mono (by omega)
lemma V.bar (g : P.V x n) (h : P.Stable) : P.V (K6.bar x) n := by
  apply exact_of (g.g.bar h)
  intro l
  exact g.not_g (by simpa only [invol] using l.bar h)

def Cong (P : Place) (n : ℤ) (x y : M) := P.G (x-y) n
lemma Cong.g (h : P.Cong n x y) : P.G (x-y) n := h
lemma Cong.refl (P : Place) (n : ℤ) (x : M) : P.Cong n x x := by
  rw [Cong,sub_self];exact P.g0 _
@[symm] lemma Cong.symm (h : P.Cong n x y) : P.Cong n y x := by
  rw [Cong,←neg_sub];exact h.g.neg
lemma Cong.trans (h : P.Cong n x y) (j : P.Cong n y u) : P.Cong n x u := by
  rw [Cong,show x-u=x-y+(y-u) by ring];exact h.g.add j.g
lemma Cong.mono (h : P.Cong n x y) (l : m≤n) : P.Cong m x y := h.g.mono l
lemma Cong.add (h : P.Cong n x y) (j : P.Cong n u v) : P.Cong n (x+u) (y+v) := by
  rw [Cong,show x+u-(y+v)=x-y+(u-v) by ring];exact h.g.add j.g
lemma Cong.sub (h : P.Cong n x y) (j : P.Cong n u v) : P.Cong n (x-u) (y-v) := by
  rw [Cong,show x-u-(y-v)=x-y-(u-v) by ring];exact h.g.sub j.g
lemma Cong.neg (h : P.Cong n x y) : P.Cong n (-x) (-y) := by
  rw [Cong,show -x- -y= -(x-y) by ring];exact h.g.neg
lemma Cong.right (h : P.Cong n x y) (r : P.Reg u) : P.Cong n (x*u) (y*u) := by
  rw [Cong,←sub_mul];exact h.g.mul_reg r
lemma Cong.left (h : P.Cong n x y) (r : P.Reg u) : P.Cong n (u*x) (u*y) := by
  rw [Cong,←mul_sub];exact r.mul_g h.g
lemma Cong.mul (h : P.Cong n x y) (j : P.Cong n u v)
    (ry : P.Reg y) (ru : P.Reg u) : P.Cong n (x*u) (y*v) :=
  (h.right ru).trans (j.left ry)
lemma Cong.pow (h : P.Cong n x y) (rx : P.Reg x) (ry : P.Reg y) (k : ℕ) :
    P.Cong n (x^k) (y^k) := by
  induction k with
  | zero => rw [pow_zero,pow_zero];exact .refl ..
  | succ k ih => rw [pow_succ,pow_succ];exact ih.mul h (ry.pow k) rx
lemma Cong.reg (h : P.Cong n x y) (l : 0≤n) (ry : P.Reg y) : P.Reg x := by
  simpa using (h.g.reg l).add ry
lemma Cong.val (h : P.Cong n x y) (hy : P.V y m) (l : m<n) : P.V x m := by
  simpa using hy.add' h.g l
lemma Cong.unit (h : P.Cong n x y) (hy : P.U y) (l : 0<n) : P.U x := U.of_v (h.val hy.v l)
lemma Cong.val_iff (h : P.Cong n x y) (l : m<n) : P.V x m ↔ P.V y m :=
  ⟨fun g => h.symm.val g l,fun g => h.val g l⟩
lemma Cong.bar (h : P.Cong n x y) (s : P.Stable) : P.Cong n (K6.bar x) (K6.bar y) := by
  rw [Cong,←map_sub];exact h.g.bar s
lemma Cong.inv (h : P.Cong n x y) (ux : P.U x) (uy : P.U y) :
    P.Cong n x⁻¹ y⁻¹ := by
  rw [Cong,show x⁻¹-y⁻¹=(y-x)/(x*y) by have := ux.ne;have := uy.ne;field_simp]
  exact h.symm.g.div_u (ux.mul uy)
lemma Cong.inc {a b : O} : P.Cong 1 (K6.inc a) (K6.inc b) ↔ P.gen∣a-b := by
  rw [Cong,←map_sub,P.dv]
lemma Cong.addG (g : P.G x n) (y : M) : P.Cong n (x+y) y := by rw [Cong,add_sub_cancel_right];exact g
lemma Cong.Gadd (g : P.G x n) (y : M) : P.Cong n (y+x) y := by rw [add_comm];exact addG g y

end Place

def R3 : Place := ⟨L,primeL⟩
def R2 : Place := ⟨p,primep⟩
theorem rt3 : R3.t=ρ := rfl
theorem rt2 : R2.t=p₀ := rfl
theorem st3 : R3.Stable := .inr barρ
theorem st2 : R2.Stable := .inl barp₀
theorem vr : R3.V ρ 1 := R3.vt
theorem vθ : R3.V θ 2 := (vr.pow 2).neg
theorem v3 : R3.V 3 6 := by rw [←θ3];exact vθ.pow 3
theorem u2 : R3.U 2 := by
  have c : R3.Cong 6 2 (-1) := by rw [Place.Cong,show (2:M)- -1=3 by ring];exact v3.g
  exact c.unit R3.u1.neg (by decide)
theorem u4 : R3.U 4 := by convert u2.mul u2 using 1;norm_num

end Next672.K6
#print axioms Next672.K6.u2
