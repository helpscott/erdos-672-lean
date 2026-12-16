import Next672.CLattice
import Next672.CBand
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 6000
namespace Next672.C150

structure Point where
  a : ℤ
  b : ℤ
  c : ℤ
  ha : 0<a
  hb : 0<b
  co : IsCoprime a b
  eq : a^3-151875*b^6=c^2

lemma p5 : Prime (5:ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)

namespace Point
variable (P : Point)

lemma not_three : ¬ 3 ∣ P.a := by
  intro h
  have e := P.eq
  obtain ⟨i,hi⟩ := h
  rw [hi] at e
  have ct : 3 ∣ P.c := Int.prime_three.dvd_of_dvd_pow
    (show 3 ∣ P.c^2 by rw [←e,mul_pow];norm_num;omega)
  obtain ⟨j,hj⟩ := ct
  rw [hj] at e
  have e1 : 3*i^3-16875*P.b^6=j^2 := by linarith only [e]
  obtain ⟨k,rfl⟩ := Int.prime_three.dvd_of_dvd_pow (show 3 ∣ j^2 by omega)
  have e2 : i^3-5625*P.b^6=3*k^2 := by linarith only [e1]
  obtain ⟨l,rfl⟩ := Int.prime_three.dvd_of_dvd_pow (show 3 ∣ i^3 by omega)
  have e3 : 9*l^3-1875*P.b^6=k^2 := by linarith only [e2]
  obtain ⟨m,rfl⟩ := Int.prime_three.dvd_of_dvd_pow (show 3 ∣ k^2 by omega)
  have e4 : 3*l^3-625*P.b^6=3*m^2 := by linarith only [e3]
  have d := Int.prime_three.dvd_of_dvd_pow (show 3 ∣ P.b^6 by omega)
  exact Int.prime_three.not_isUnit (P.co.isUnit_of_dvd' ⟨_,hi⟩ d)

lemma c_three : ¬3 ∣ P.c := by
  intro h
  have u := dvd_pow_self P.c (by decide : 2≠0)
  apply P.not_three
  apply Int.prime_three.dvd_of_dvd_pow (n:=3)
  have := h.trans u
  have := P.eq
  omega

lemma c_ne : P.c≠0 := by intro h;exact P.c_three (by rw [h];simp)

lemma five_bad (h : 5 ∣ P.c) : 25 ∣ P.a ∧ ∃ D : ℤ, P.c=25*D ∧ ¬5 ∣ D := by
  have e := P.eq
  obtain ⟨j,hj⟩ := h
  rw [hj,mul_pow] at e
  norm_num at e
  have ha := p5.dvd_of_dvd_pow (show 5 ∣ P.a^3 by omega)
  obtain ⟨i,hi⟩ := ha
  rw [hi] at e
  have e1 : 5*i^3-6075*P.b^6=j^2 := by linarith only [e]
  obtain ⟨D,rfl⟩ := p5.dvd_of_dvd_pow (show 5 ∣ j^2 by omega)
  have e2 : i^3-1215*P.b^6=5*D^2 := by linarith only [e1]
  obtain ⟨l,rfl⟩ := p5.dvd_of_dvd_pow (show 5 ∣ i^3 by omega)
  refine ⟨⟨l,by omega⟩,D,by omega,?_⟩
  rintro ⟨m,rfl⟩
  have e3 : 25*l^3-243*P.b^6=25*m^2 := by linarith only [e2]
  have d := p5.dvd_of_dvd_pow (show 5 ∣ P.b^6 by omega)
  exact p5.not_isUnit (P.co.isUnit_of_dvd' ⟨_,hi⟩ d)

lemma cop_cb : IsCoprime P.c P.b := by
  have s : IsCoprime P.b (P.c*P.c) := by
    rw [←sq,←P.eq,show P.a^3-151875*P.b^6=P.a^3+P.b*(-151875*P.b^5) by ring]
    exact P.co.symm.pow_right.add_mul_left_right _
  exact s.of_mul_right_left.symm

def Split (h D : ℤ) : Prop :=
  (h=1 ∨ (h=5 ∧ 25 ∣ P.a)) ∧ P.c=h^2*D ∧
  IsCoprime D 3 ∧ IsCoprime D 5 ∧ IsCoprime D P.b

lemma split_point : ∃ h D, P.Split h D := by
  have t : IsCoprime P.c 3 := (Int.prime_three.coprime_iff_not_dvd.mpr P.c_three).symm
  by_cases h : 5 ∣ P.c
  · obtain ⟨ha,D,e,d⟩ := P.five_bad h
    have b := P.cop_cb
    rw [e] at t b
    exact ⟨5,D,.inr ⟨rfl,ha⟩,by norm_num;exact e,t.of_mul_left_right,
      (p5.coprime_iff_not_dvd.mpr d).symm,b.of_mul_left_right⟩
  · exact ⟨1,P.c,.inl rfl,by simp,t,(p5.coprime_iff_not_dvd.mpr h).symm,P.cop_cb⟩

namespace Split
variable {P} {h D : ℤ} (e : P.Split h D)
include e
lemma dn : D≠0 := by
  intro z
  exact P.c_ne (by rw [e.2.1,z,mul_zero])

lemma hn : h≠0 := by have := e.1;omega
lemma h4 : h^4≤625 := by rcases e.1 with rfl|⟨rfl,_⟩ <;> decide
lemma dc : IsCoprime D 151875 := by
  rw [show (151875:ℤ)=3^5*5^4 by decide]
  exact e.2.2.1.pow_right.mul_right e.2.2.2.1.pow_right

lemma da : IsCoprime D P.a := by
  have s : IsCoprime D (P.a*P.a*P.a) := by
    rw [←sq,←pow_succ,show P.a^3=151875*P.b^6+D*(h^4*D) by
      have m := P.eq
      rw [e.2.1] at m
      linarith only [m]]
    exact (e.dc.mul_right e.2.2.2.2.pow_right).add_mul_left_right _
  exact s.of_mul_right_right

lemma co : IsCoprime D (3*(15*P.b^2)^2*h) := by
  have c3 := e.2.2.1
  have c5 := e.2.2.2.1
  have c15 : IsCoprime D 15 := by rw [show (15:ℤ)=3*5 by decide];exact c3.mul_right c5
  have ch : IsCoprime D h := by
    rcases e.1 with rfl|⟨rfl,_⟩
    · exact isCoprime_one_right
    · exact c5
  exact (c3.mul_right (c15.mul_right e.2.2.2.2.pow_right).pow_right).mul_right ch
end Split
end Point
end Next672.C150
#print axioms Next672.C150.Point.split_point
#print axioms Next672.C150.Point.Split.da
