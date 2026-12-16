import Next672.CPoint
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 6000
namespace Next672.C150

/-- An explicit quotient in the order with basis 1, ∛45, ∛75. -/
theorem Point.cover (P : Point) :
    ∃ u v w x y z : ℤ, Rel P.a (15*P.b^2) u v w x y z ∧
      IsSq x y z ∧ norm3 x y z≠0 := by
  obtain ⟨h,D,e⟩ := P.split_point
  obtain ⟨s,l,ltc⟩ := make_lattice P.a e.co
  obtain ⟨t,f,lt,ut,lf,uf,t3,t2,f2,tf⟩ := roots_exist
  let r : ℤ := 15*P.b^2
  have eq : P.a^3-45*r^3=P.c^2 := by
    rw [←P.eq];dsimp only [r];ring
  have n : h^2*D≠0 := by rw [←e.2.1];exact P.c_ne
  have eq' : P.a^3-45*r^3=(h^2*D)^2 := by rwa [←e.2.1]
  have er : (P.a:ℝ)^3-45*(r:ℝ)^3=((h:ℝ)^2*D)^2 := by exact_mod_cast eq'
  have ef : ((P.a:ℝ)-r*t)*((P.a:ℝ)^2+P.a*r*t+(r*t)^2)=((h:ℝ)^2*D)^2 := by
    linear_combination er-(r:ℝ)^3*t3
  have ap : 0 < (P.a:ℝ) := by exact_mod_cast P.ha
  have rp : 0 < (r:ℝ) := by
    have : 0<r := by dsimp only [r]; have := P.hb;positivity
    exact_mod_cast this
  have tp : 0<t := by linarith
  have β : 0 < (P.a:ℝ)^2+P.a*r*t+(r*t)^2 := by positivity
  have α : 0 < (P.a:ℝ)-r*t := by
    have z : ((h:ℝ)^2*D) ≠ 0 := by exact_mod_cast n
    exact pos_of_mul_pos_left (ef.symm ▸ sq_pos_of_ne_zero z) β.le
  obtain ⟨i,j,k,u⟩ := box_point tf e.hn e.dn α β ef s l
  let V := h*(D*i-s*j-l*k)
  let W := h*j
  have tiny : Tiny t f P.a r V W k := u
  have bad : h=1 ∨ (h=5 ∧ 25 ∣ P.a ∧ 5 ∣ r) := by
    rcases e.1 with l1|⟨l2,l3⟩
    · exact .inl l1
    · exact .inr ⟨l2,l3,by dsimp [r];omega⟩
  obtain ⟨x,y,z,q⟩ := quotient_exists bad e.co eq' n
    (dvd_mul_right h (D*i-s*j-l*k)) (dvd_mul_right h j) (ltc i j k)
  refine ⟨V,W,k,x,y,z,q,small_square lt ut lf uf t3 t2 f2 tf α β tiny q
    (shape P.co P.eq) P.c_ne eq,?_⟩
  intro zero
  have a := rel_norm q
  rw [zero,mul_zero] at a
  exact pow_ne_zero 2 (norm_ne _ _ _ tiny.1) a.symm

/-- Multiplication used only for rational arithmetic in this cubic algebra. -/
@[ext] structure E where
  x : ℚ
  y : ℚ
  z : ℚ

namespace E
def mul (a b : E) : E :=
  ⟨a.x*b.x+15*(a.y*b.z+a.z*b.y),a.x*b.y+a.y*b.x+5*a.z*b.z,
    a.x*b.z+a.z*b.x+3*a.y*b.y⟩
def inv (a : E) : E :=
  let N := norm3 a.x a.y a.z
  ⟨(a.x^2-15*a.y*a.z)/N,(5*a.z^2-a.x*a.y)/N,(3*a.y^2-a.x*a.z)/N⟩

lemma comm (a b : E) : mul a b=mul b a := by ext <;> simp only [mul] <;> ring
lemma assoc (a b c : E) : mul (mul a b) c=mul a (mul b c) := by
  ext <;> simp only [mul] <;> ring
lemma one (a : E) : mul a ⟨1,0,0⟩=a := by ext <;> simp [mul]

lemma cancel (a : E) (nz : norm3 a.x a.y a.z≠0) : mul a (inv a)=⟨1,0,0⟩ := by
  ext <;> simp only [mul,inv] <;> field_simp <;> unfold norm3 <;> ring

lemma recover {a b c : E} (eq : mul a (mul c c) = mul b b) (nz : norm3 c.x c.y c.z ≠0) :
    mul (mul b (inv c)) (mul b (inv c)) = a := by
  rw [assoc,←assoc (inv c) b,comm (inv c) b,assoc b,←assoc b b,←eq,assoc a,assoc c c,
    ←assoc c (inv c),cancel c nz,comm ⟨1,0,0⟩,one,cancel c nz,one]

end E

theorem Point.root (P : Point) : ∃ i j k : ℚ, (P.a:ℚ)=i^2+30*j*k ∧
    -15*(P.b:ℚ)^2=2*i*j+5*k^2 ∧ 0=2*i*k+3*j^2 := by
  obtain ⟨u,v,w,x,y,z,e,⟨r,s,t,rfl,rfl,rfl⟩,ne⟩ := P.cover
  rw [norm_sq] at ne
  have n : norm3 r s t≠0 := by intro z;rw [z,zero_pow (by decide)] at ne;contradiction
  let C : E := ⟨r,s,t⟩
  let B : E := ⟨u,v,w⟩
  let A : E := ⟨P.a,-15*(P.b:ℚ)^2,0⟩
  have nz : norm3 C.x C.y C.z≠0 := by
    dsimp only [C]
    unfold norm3 at n ⊢
    exact_mod_cast n
  have g : E.mul A (E.mul C C) = E.mul B B := by
    obtain ⟨ex,ey,ez⟩ := e
    ext <;> simp only [E.mul,A,B,C,mul_zero,zero_mul,add_zero] <;>
      norm_cast <;> rw [show Int.negSucc 14 = -(15:ℤ) by rfl] <;> linarith only [ex,ey,ez]
  let D := E.mul B (E.inv C)
  have d : E.mul D D=A := E.recover g nz
  have a := congrArg E.x d
  have b := congrArg E.y d
  have c := congrArg E.z d
  dsimp only [A,E.mul] at a b c
  exact ⟨D.x,D.y,D.z,by linarith only [a],by linarith only [b],by linarith only [c]⟩



lemma reduce_den {a b c d : ℤ} (ab : IsCoprime a b) (cd : IsCoprime c d)
    (bp : 0<b) (dp : 0<d)
    (e : (a^3-151875*b^3)*d^2=c^2*b^3) :
    ∃ t : ℤ, 0<t ∧ b=t^2 ∧ d=t^3 := by
  have co : IsCoprime (b^3) (a^3-151875*b^3) := by
    rw [show a^3-151875*b^3=a^3+b^3*(-151875) by ring]
    exact ab.symm.pow_left.pow_right.add_mul_left_right _
  have v : b^3 ∣ d^2 :=
    co.dvd_of_dvd_mul_left (by rw [e];exact dvd_mul_left _ _)
  have w : d^2 ∣ b^3 :=
    cd.symm.pow_left.pow_right.dvd_of_dvd_mul_left (by rw [←e];exact dvd_mul_left _ _)
  have eq : b^3=d^2 :=
    le_antisymm (Int.le_of_dvd (by positivity) v) (Int.le_of_dvd (by positivity) w)
  obtain ⟨t,ht⟩ := (Int.pow_dvd_pow_iff (n:=2) (by decide)).mp
    (show b^2 ∣ d^2 from (pow_dvd_pow b (by decide : 2≤3)).trans v)
  have tp : 0 < t := pos_of_mul_pos_right (ht ▸ dp) bp.le
  have bt : b=t^2 := by
    rw [ht,mul_pow,pow_succ] at eq
    exact mul_left_cancel₀ (pow_ne_zero _ bp.ne') eq
  exact ⟨t,tp,bt,by rw [ht,bt];ring⟩

theorem rational_point {x y : ℚ} (e : x^3-151875=y^2) :
    ∃ P : Point, x=(P.a:ℚ)/P.b^2 ∧ y=(P.c:ℚ)/P.b^3 := by
  have xp : 0 < (x.den:ℤ) := by exact_mod_cast x.den_pos
  have yp : 0 < (y.den:ℤ) := by exact_mod_cast y.den_pos
  have n : ((x.num:ℚ)^3-151875*(x.den:ℚ)^3)*(y.den:ℚ)^2=(y.num:ℚ)^2*(x.den:ℚ)^3 := by
    rw [←Rat.num_div_den x,←Rat.num_div_den y] at e
    have nx : (x.den:ℚ)≠0 := by exact_mod_cast x.den_pos.ne'
    have ny : (y.den:ℚ)≠0 := by exact_mod_cast y.den_pos.ne'
    field_simp at e
    linarith only [e]
  have m : (x.num^3-151875*(x.den:ℤ)^3)*(y.den:ℤ)^2=y.num^2*(x.den:ℤ)^3 :=
    by exact_mod_cast n
  obtain ⟨t,tp,xt,yt⟩ := reduce_den x.isCoprime_num_den y.isCoprime_num_den xp yp m
  have eq : x.num^3-151875*t^6=y.num^2 := by
    rw [xt,yt,←pow_mul,←pow_mul] at m
    exact mul_right_cancel₀ (pow_ne_zero 6 tp.ne') m
  have ap : 0<x.num := by
    have p : 0<151875*t^6 := by positivity
    have g : 0<x.num^3 := by linarith [sq_nonneg y.num]
    by_contra! h
    exact g.not_ge (by rw [show x.num^3=x.num^2*x.num by ring];exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) h)
  have co : IsCoprime x.num t := by
    have a := x.isCoprime_num_den
    rw [xt,sq] at a
    exact a.of_mul_right_left
  have ux : (x.den:ℚ)=(t:ℚ)^2 := by exact_mod_cast xt
  have uy : (y.den:ℚ)=(t:ℚ)^3 := by exact_mod_cast yt
  refine ⟨⟨x.num,t,y.num,ap,tp,co,eq⟩,?_,?_⟩
  · dsimp only;rw [←ux,Rat.num_div_den]
  · dsimp only;rw [←uy,Rat.num_div_den]
end Next672.C150
#print axioms Next672.C150.rational_point
#print axioms Next672.C150.Point.root
