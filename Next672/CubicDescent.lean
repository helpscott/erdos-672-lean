module
public import OAI.NumberTheory.Beal.QuarticCube.Progression
import all OAI.NumberTheory.Beal.QuarticCube.Progression
import OAI.NumberTheory.Beal.Eisenstein.TwoCube
import Mathlib.Tactic.LinearCombination
/-!
Derived from OpenAI, QuarticCube/Progression.lean, commit
d8a83e95f2784780115951f4e26343f0de305676 (Apache 2.0).
We drop the parity condition on (x+y)/2. The two outer factors in the
descended product are odd because the chosen Eisenstein cube root
has coprime coordinates and even imaginary coordinate.
-/
set_option autoImplicit false
namespace OAI.NumberTheory.Beal.QuarticCube.AP
open QuadraticAlgebra Eisenstein

private def Obstruction (t : ℤ) : Prop :=
  t ≠ 0 ∧ IsCoprime t 3 ∧ ∃ x y z : ℤ, x ≠ y ∧ IsCoprime x y ∧
    x + y = -2 * t ∧ x ^ 3 + y ^ 3 = 2 * z ^ 3

private lemma parameters672 {t : ℤ} (h : Obstruction t) :
    ∃ u v s : ℤ, v ≠ 0 ∧ IsCoprime u v ∧ Odd (u + 3*v) ∧ Odd (u - 3*v) ∧ t = s ^ 3 ∧
      t = u * ((u + 3 * v) * (u - 3 * v)) := by
  rcases h with ⟨-, ht, x, y, z, hne, hc, ht', he⟩
  obtain ⟨e, α, he1, he2, hα, hcα, -⟩ := pair hc
  have he0 : e = 0 := by rw [cop3] at ht; omega
  have hoc := pair_coprime hα hcα
  rw [he0, pow_zero, one_mul] at hα
  have hr : α.re = -y := by simp [← hα, sq]
  have hi : α.im = x - y := by simp [← hα, sq, sub_eq_add_neg]
  have hp : α.norm * t = (-z) ^ 3 := by
    have : α.norm * (x + y) = x ^ 3 + y ^ 3 := by rw [norm_def, hr, hi]; ring
    apply mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by decide)
    linear_combination -this - he + α.norm * ht'
  rw [ht'] at hcα
  obtain ⟨⟨n, hn⟩, s, hs⟩ := Int.eq_pow_of_mul_eq_pow_odd
    hcα.of_mul_right_right (by decide) hp
  have hn' : α * star α = (n : Eisenstein) ^ 3 := by
    rw [← cast_norm, hn, Int.cast_pow]
  obtain ⟨a, ha⟩ := exists_associated_pow_of_mul_eq_pow' hoc hn'
  have ho := odd_or_odd hc
  rw [Int.odd_iff, Int.odd_iff] at ho
  obtain ⟨b, hb, hb'⟩ := absorb (by rw [Int.odd_iff]; omega) (by rw [Int.even_iff]; omega) ha
  rw [hb', star_pow, IsCoprime.pow_iff (by decide) (by decide)] at hoc
  obtain ⟨v, hv⟩ := even_iff_two_dvd.mp hb
  have hc' := coprime_coord hoc
  rw [hv] at hc'
  have br : Odd b.re := Int.isCoprime_two_right.mp hc'.of_mul_right_left
  refine ⟨b.re - v, v, s, ?_, ?_, ?_, ?_, hs, ?_⟩
  · intro hv0
    rw [hv0, mul_zero] at hv
    rw [hb'] at hi
    simp [pow_succ, hv] at hi
    omega
  · have := coprime_coord hoc
    rw [hv] at this
    simpa [sub_eq_add_neg] using this.of_mul_right_right.add_mul_left_left (-1)
  · rw [Int.odd_iff] at br ⊢; omega
  · rw [Int.odd_iff] at br ⊢; omega
  · have htr : 2 * α.re - α.im = 2 * t := by omega
    apply mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by decide)
    rw [← htr, hb']
    simp [pow_succ, hv]
    ring

private lemma step672 {t : ℤ} (h : Obstruction t) : ∃ t' : ℤ, t'.natAbs < t.natAbs ∧ Obstruction t' := by
  obtain ⟨u, v, s, hv, hc, hp, hm, hs, ht⟩ := parameters672 h
  have hu3 : IsCoprime u 3 := by
    have := h.2.1
    rw [ht] at this
    exact this.of_mul_left_left
  have hplus : IsCoprime u (u + 3 * v) := by
    simpa using (hu3.mul_right hc).mul_add_left_right 1
  have hminus : IsCoprime u (u - 3 * v) := by
    simpa [sub_eq_add_neg] using (hu3.mul_right hc).neg_right.mul_add_left_right 1
  have hboth : IsCoprime (u + 3 * v) (u - 3 * v) := by
    rw [show u - 3 * v = 2 * u - (u + 3 * v) * 1 by ring,
      IsCoprime.sub_mul_left_right_iff]
    exact (Int.isCoprime_two_right.mpr hp).mul_right hplus.symm
  obtain ⟨⟨z, hz⟩, n, hn⟩ := Int.eq_pow_of_mul_eq_pow_odd
    (hplus.mul_right hminus) (by decide) (ht.symm.trans hs)
  obtain ⟨⟨x, hx⟩, y, hy⟩ := Int.eq_pow_of_mul_eq_pow_odd hboth (by decide) hn
  have hne : x ≠ y := by rintro rfl; omega
  rw [hx,Int.odd_iff] at hp
  rw [hy,Int.odd_iff] at hm
  have hpar : (x + y) % 2 = 0 := by
    have := cube4 x
    have := cube4 y
    omega
  obtain ⟨t', ht'⟩ : -2 ∣ x + y := neg_dvd.mpr (by omega)
  rw [hx, hy, IsCoprime.pow_iff (by decide) (by decide)] at hboth
  have cop' : IsCoprime t' 3 := by
    rw [cop3] at hu3 ⊢
    have := cube3 x
    have := cube3 y
    omega
  have tn : t' ≠ 0 := by rw [cop3] at cop'; omega
  refine ⟨t', ?_, tn, cop', x, y, z, hne, hboth, ht', by omega⟩
  · have hb {a : ℤ} (ha : a ^ 3 ∣ t) : a.natAbs ≤ t.natAbs := by
      have hodd := h.1
      exact Nat.le_of_dvd (by omega)
        (Int.natAbs_dvd_natAbs.mpr ((dvd_pow_self a (by decide : 3 ≠ 0)).trans ha))
    have bx := hb (a := x) (by rw [ht, hx]; exact dvd_mul_of_dvd_right (dvd_mul_right ..) _)
    have by' := hb (a := y) (by rw [ht, hy]; exact dvd_mul_of_dvd_right (dvd_mul_left ..) _)
    omega

public theorem generalDescent {x y z : ℤ} (hne : x ≠ y) (hc : IsCoprime x y)
    (h3 : ¬ 3 ∣ x + y) (he : x ^ 3 + y ^ 3 = 2 * z ^ 3) : False := by
  have := cube4 x
  have := cube4 y
  obtain ⟨t, ht⟩ : -2 ∣ x + y := neg_dvd.mpr (by omega)
  have hbad : Obstruction t :=
    ⟨by omega, by rw [cop3]; omega, x, y, z, hne, hc, ht, he⟩
  suffices h : ∀ u : ℤ, ¬Obstruction u from h t hbad
  intro u
  induction u using (measure Int.natAbs).wf.induction with
  | h u ih =>
    intro hu
    obtain ⟨u', hlt, hu'⟩ := step672 hu
    exact ih u' hlt hu'


/-- In the other branch 3 divides the half sum.  The removal of sqrt(-3)
makes the new triple of coprime factors v, u+v, u-v. -/
private lemma ramifiedParameters {x y z : ℤ} (hne : x ≠ y) (hc : IsCoprime x y)
    (h3 : 3 ∣ x+y) (he : x^3+y^3 = 2*z^3) :
    ∃ u v s : ℤ, u ≠ 0 ∧ IsCoprime u v ∧ Odd (u+v) ∧
      v*((u+v)*(u-v)) = s^3 ∧ x+y = 18*(v*((u+v)*(u-v))) := by
  have := cube4 x
  have := cube4 y
  obtain ⟨t,ht⟩ : 2 ∣ x+y := by omega
  obtain ⟨e, α, _, he2, hα, hcα, hc3⟩ := pair hc
  have hoc := pair_coprime hα hcα
  rw [he2.mpr h3,pow_one] at hα
  obtain ⟨hx,hy⟩ : x = α.re + α.im ∧ y = 2*α.im-α.re := by
    have hr := congrArg re hα
    have hi := congrArg im hα
    simp [sqrtm3,sq] at hr hi
    omega
  have hp : α.norm * (3*t) = z^3 := by
    have h : 3*α.norm * (x+y) = x^3 + y^3 := by rw [norm_def,hx,hy]; ring
    apply mul_left_cancel₀ (show (2:ℤ) ≠ 0 by decide)
    linear_combination h + he - 3*α.norm * ht
  rw [ht] at hcα
  obtain ⟨⟨n, hn⟩, s, hs⟩ := Int.eq_pow_of_mul_eq_pow_odd
    (hc3.mul_right hcα.of_mul_right_right) (by decide) hp
  have hn' : α * star α = (n : Eisenstein) ^ 3 := by
    rw [← cast_norm, hn, Int.cast_pow]
  obtain ⟨a, ha⟩ := exists_associated_pow_of_mul_eq_pow' hoc hn'
  have ho := odd_or_odd hc
  rw [Int.odd_iff, Int.odd_iff] at ho
  obtain ⟨b, hb, hb'⟩ := absorb (by rw [Int.odd_iff]; omega) (by rw [Int.even_iff]; omega) ha
  rw [hb', star_pow, IsCoprime.pow_iff (by decide) (by decide)] at hoc
  obtain ⟨v, hv⟩ := even_iff_two_dvd.mp hb
  have hc' := coprime_coord hoc
  rw [hv] at hc'
  have br : Odd b.re := Int.isCoprime_two_right.mp hc'.of_mul_right_left
  let u := b.re-v
  have him : α.im = 6*(v*((u+v)*(u-v))) := by
    rw [hb']
    simp [pow_succ,hv,u]
    ring
  have hre : 2*α.re-α.im = 2*u*(u^2-9*v^2) := by
    rw [hb']
    simp [pow_succ,hv,u]
    ring
  have hu : u ≠ 0 := by
    intro r
    rw [r, mul_zero, zero_mul] at hre
    omega
  have sm := cube3 s
  obtain ⟨w,hw⟩ : 3 ∣ s := by omega
  rw [hw,mul_pow] at hs
  refine ⟨u,v,w,hu,?_,?_,?_,?_⟩
  · simpa [u,sub_eq_add_neg] using hc'.of_mul_right_right.add_mul_left_left (-1)
  · simpa [u] using br
  · omega
  · omega

private lemma ramifiedStep {x y z : ℤ} (hne : x ≠ y) (hc : IsCoprime x y)
    (h3 : 3 ∣ x+y) (he : x^3+y^3 = 2*z^3) (nz : x+y ≠ 0) :
    ∃ a b c : ℤ, a ≠ b ∧ IsCoprime a b ∧ a+b ≠ 0 ∧
      a^3+b^3=2*c^3 ∧ (a+b).natAbs < (x+y).natAbs := by
  obtain ⟨u,v,s,hu,co,ho,eq,hs⟩ := ramifiedParameters hne hc h3 he
  have cp : IsCoprime v (u+v) := by simpa using co.symm.add_mul_left_right 1
  have cm : IsCoprime v (u-v) := by simpa [sub_eq_add_neg] using co.symm.add_mul_left_right (-1)
  have cb : IsCoprime (u+v) (u-v) := by
    rw [show u-v = (u+v) * 1 - 2*v by ring, ← neg_sub, IsCoprime.neg_right_iff,
      IsCoprime.sub_mul_left_right_iff]
    exact (Int.isCoprime_two_right.mpr ho).mul_right cp.symm
  obtain ⟨⟨c,hc'⟩,w,hw⟩ := Int.eq_pow_of_mul_eq_pow_odd (cp.mul_right cm) (by decide) eq
  obtain ⟨⟨a,ha⟩,b,hb⟩ := Int.eq_pow_of_mul_eq_pow_odd cb (by decide) hw
  have cn : v ≠ 0 := by intro h; rw [h,zero_mul,mul_zero] at hs; contradiction
  have pa : a ≠ -b := by intro e; rw [e,neg_pow] at ha; norm_num at ha; omega
  have pb : a + -b ≠ 0 := by intro e; have : a=b := (by omega); rw [this] at ha; omega
  have hpow : a^3+(-b)^3=2*c^3 := by rw [neg_pow]; norm_num; omega
  rw [ha,hb,IsCoprime.pow_iff (by decide) (by decide)] at cb
  refine ⟨a,-b,c,pa,cb.neg_right,pb,hpow,?_⟩
  let R := v*((u+v)*(u-v))
  have nn : R ≠ 0 := by intro e; change x+y = 18*R at hs; rw [e,mul_zero] at hs; contradiction
  have le {d : ℤ} (h : d^3 ∣ R) : d.natAbs ≤ R.natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr nn) (Int.natAbs_dvd_natAbs.mpr
      ((dvd_pow_self d (by decide : 3 ≠ 0)).trans h))
  have ba := le (d:=a) (by unfold R; rw [←ha]; exact dvd_mul_of_dvd_right (dvd_mul_right ..) _)
  have bb := le (d:=b) (by unfold R; rw [←hb]; exact dvd_mul_of_dvd_right (dvd_mul_left ..) _)
  change x+y = 18*R at hs
  omega

public theorem no_three_cubes {x y z : ℤ} (hne : x ≠ y) (hc : IsCoprime x y)
    (nz : x + y ≠ 0) (he : x^3+y^3 = 2*z^3) : False := by
  suffices h : ∀ m : ℕ, ∀ a b c : ℤ, (a+b).natAbs = m → a ≠ b → IsCoprime a b →
      a+b ≠ 0 → a^3+b^3=2*c^3 → False from h _ x y z rfl hne hc nz he
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro a b c hm hab co ne eq
    by_cases h3 : 3 ∣ a+b
    · obtain ⟨a',b',c',n',p',s',e',lt⟩ := ramifiedStep hab co h3 eq ne
      exact ih _ (lt.trans_eq hm) a' b' c' rfl n' p' s' e'
    · exact generalDescent hab co h3 eq

end OAI.NumberTheory.Beal.QuarticCube.AP
#print axioms OAI.NumberTheory.Beal.QuarticCube.AP.no_three_cubes
