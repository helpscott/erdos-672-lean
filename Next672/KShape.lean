import Next672.KPoint
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 10000
namespace Next672.K6
open NumberField Module
open scoped NumberField nonZeroDivisors

def Fam (a b c x : M) := ∃ i j k : ℕ, Cb x (a^i*b^j*c^k)

namespace Fam
variable {a b c x y : M}

lemma a1 (a b c : M) : Fam a b c a := ⟨1,0,0,Cb.of_eq (by ring)⟩
lemma a2 (a b c : M) : Fam a b c b := ⟨0,1,0,Cb.of_eq (by ring)⟩
lemma a3 (a b c : M) : Fam a b c c := ⟨0,0,1,Cb.of_eq (by ring)⟩
lemma one (a b c : M) : Fam a b c 1 := ⟨0,0,0,Cb.of_eq (by ring)⟩
lemma cb (h : Fam a b c x) (e : Cb y x) : Fam a b c y := by
  obtain ⟨i,j,k,r⟩ := h
  exact ⟨_,_,_,e.trans r⟩
lemma mul (h : Fam a b c x) (g : Fam a b c y) : Fam a b c (x*y) := by
  obtain ⟨i,j,k,r⟩ := h
  obtain ⟨i',j',k',r'⟩ := g
  exact ⟨i+i',j+j',k+k',(r.mul r').trans (Cb.of_eq (by simp only [pow_add];ring))⟩
lemma pow (h : Fam a b c x) (n : ℕ) : Fam a b c (x^n) := by
  induction n with
  | zero => rw [pow_zero];exact one ..
  | succ n ih => rw [pow_succ];exact ih.mul h
lemma sqrt (h : Fam a b c (x^2)) (nz : x≠0) : Fam a b c x := by
  have d := h.pow 2
  rw [←pow_mul] at d
  exact d.cb (Cb.fourth nz).symm

lemma reps (h : Fam a b c x) (ha : a≠0) (hb : b≠0) (hc : c≠0) :
    ∃ i j k : Fin 3, Cb x (a^i.val*b^j.val*c^k.val) := by
  obtain ⟨i,j,k,d⟩ := h
  exact ⟨⟨_,Nat.mod_lt i (by decide)⟩,⟨_,Nat.mod_lt j (by decide)⟩,⟨_,Nat.mod_lt k (by decide)⟩,
    d.trans (((Cb.reduce a ha i).mul (Cb.reduce b hb j)).mul (Cb.reduce c hc k))⟩
end Fam

variable {x y : M}
abbrev First (x : M) := Fam 2 f (-p₀) x
abbrev Dual (x : M) := Fam ζ ε H x

lemma firstqr : First (π₁*π₂) := by
  have h := ((Fam.a1 2 f (-p₀)).mul (Fam.a2 ..)).mul ((Fam.a3 ..).pow 2)
  apply h.cb
  have e : (π₁*π₂)*p₀^3=2*f*(-p₀)^2 := by rw [←two];ring
  exact (Cb.drop p₀ne _).symm.trans (Cb.of_eq e)

theorem Eeq.first (h : Eeq x y) (hx : x≠0) (fx : bar x=x) (fy : bar y=y) :
    First (al x y) := by
  obtain ⟨⟨a,b,c⟩,i,j,k,l,u,d⟩ := h.built hx
  rw [u (fun z => z),pow_zero,mul_one] at d
  have z := d.mul d.bar
  have w : bar (al x y)=al x y := by simp [al,map_ofNat,fx,fy]
  rw [w,←sq,map_mul,map_mul,map_mul,map_pow,map_pow,map_pow,barp₀,barπ₁,barπ₂] at z
  apply Fam.sqrt _ (h.nz hx)
  have p : First (p₀^2) := by
    convert (Fam.a3 2 f (-p₀)).pow 2 using 1;ring
  have q := (((Fam.a2 2 f (-p₀)).pow c.val).pow 2).mul (p.pow i)
  apply (q.mul (firstqr.pow (j+k))).cb
  apply z.trans
  apply Cb.of_eq
  have r : combo (a,b,c)*bar (combo (a,b,c))=(f^c.val)^2 := normpart ..
  rw [←r,pow_add,mul_pow,mul_pow];ring

def ratio (x : M) := x/bar x

lemma ratio_mul (x y : M) : ratio (x*y)=ratio x*ratio y := by
  rw [ratio,ratio,ratio,map_mul,mul_div_mul_comm]
lemma ratio_pow (x : M) (n : ℕ) : ratio (x^n)=ratio x^n := by
  rw [ratio,ratio,map_pow,div_pow]
lemma ratio_unit (h : x*bar x=1) : ratio x=x^2 := by
  have u : bar x≠0 := right_ne_zero_of_mul (by rw [h];exact one_ne_zero : x*bar x≠0)
  rw [ratio,div_eq_iff u,sq,mul_assoc,h,mul_one]
lemma ratio_q : Dual (ratio π₁) := by
  apply ((Fam.a3 ζ ε H).pow 2).cb
  have g : H^2 = ratio π₁ * (π₁*π₂)^3 := by
    rw [ratio,barπ₁,H];have := π₂ne;field_simp
  rw [g];exact (Cb.drop (mul_ne_zero π₁ne π₂ne) _).symm
lemma ratio_r : Dual (ratio π₂) := by
  apply (Fam.a3 ζ ε H).cb
  have g : H = ratio π₂ * (-π₁)^3 := by
    rw [ratio,barπ₂,H];have := π₁ne;field_simp
  rw [g];exact (Cb.drop (neg_ne_zero.mpr π₁ne) _).symm
lemma ratio_f : Dual (ratio f) := by rw [ratio,barf,div_self fne];exact Fam.one ..
lemma ratio_p : Dual (ratio p₀) := by rw [ratio,barp₀,div_self p₀ne];exact Fam.one ..
lemma ratio_l : Dual (ratio ρ) := by
  rw [ratio,barρ,show ρ / -ρ= -1 by have := ρne;field_simp]
  exact (Fam.one ..).cb (Cb.refl _).neg

theorem Deq.dual (h : Deq x y) (hx : x≠0) (fx : bar x=x) (fy : bar y=y) :
    Dual (be x y) := by
  obtain ⟨⟨a,b,c⟩,i,j,k,l,_,d⟩ := h.built hx
  have z := d.div d.bar
  have w : bar (be x y)=y-K6.w*(3*x-9) := by simp [be,map_ofNat,fx,fy];ring
  apply Fam.sqrt _ (h.nz hx)
  have v : be x y * bar (be x y)=x^3 := by rw [w];exact h.prod
  have e : Cb (be x y ^ 2) (ratio (be x y)) := by
    have nz : bar (be x y)≠0 := by rw [map_ne_zero];exact h.nz hx
    exact ⟨x,hx,by rw [ratio,←v];field_simp⟩
  have g : Dual (ratio (combo (a,b,c)*p₀^i*π₁^j*π₂^k*ρ^l)) := by
    simp only [combo,combos,ratio_mul,ratio_pow,ratio_unit normζ,ratio_unit norm_eps]
    exact (((((((Fam.a1 ζ ε H).pow 2).pow _).mul (((Fam.a2 ..).pow 2).pow _)).mul
      (ratio_f.pow _)).mul (ratio_p.pow _)).mul (ratio_q.pow _)).mul (ratio_r.pow _) |>.mul
      (ratio_l.pow _)
  exact g.cb (e.trans z)
end Next672.K6
#print axioms Next672.K6.Eeq.first
#print axioms Next672.K6.Deq.dual
