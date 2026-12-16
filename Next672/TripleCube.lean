module
public import Next672.CubicDescent
public import OAI.NumberTheory.Beal.Eisenstein.TwoCube
import Mathlib.Tactic.LinearCombination
/-! Descent on x³ + y³ = 3 z³. We use the Eisenstein pair lemma of
OpenAI and the elementary identity for the second coordinate of a cube.
The pairing step follows the style of QuarticCube/Progression.lean.
-/
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace OAI.NumberTheory.Beal.QuarticCube.AP
open QuadraticAlgebra Eisenstein

private lemma imcube (a : Eisenstein) :
    (a^3).im = 3*a.re*a.im*(a.re-a.im) := by
  simp [pow_succ];ring

private lemma removeUnit {α b : Eisenstein} (h : Associated (b^3) α)
    (h₁ : 3 ∣ α.im) (h₂ : ¬ 3 ∣ α.re) : ∃ c : Eisenstein, α = c^3 := by
  obtain ⟨u,hu⟩ := h.symm
  have h : 3 ∣ (α * (u : Eisenstein)).im := by
    rw [hu, imcube]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
  rcases unit_cases u.isUnit with e | e | e | e | e | e <;> rw [e] at h hu
  · exact ⟨b, by simpa using hu⟩
  · exact ⟨-b,by rw [(by decide : Odd 3).neg_pow, ← hu, mul_neg_one, neg_neg]⟩
  all_goals simp [sq] at h
  all_goals omega

private lemma transformThree {x y z : ℤ} (hc : IsCoprime x y) (he : x^3+y^3=3*z^3) :
    ∃ r s t u : ℤ, r+s+t=0 ∧ IsCoprime r s ∧ IsCoprime r t ∧ IsCoprime s t ∧
        x+y = 9*(r*s*t) ∧ r*s*t=3*u^3 := by
  have h3 : 3 ∣ x+y := by have := cube3 x; have := cube3 y; omega
  obtain ⟨e,α,_,he2,hα,hcα,hc3⟩ := pair hc
  have hoc := pair_coprime hα hcα
  rw [he2.mpr h3,pow_one] at hα
  obtain ⟨hx,hy⟩ : x = α.re + α.im ∧ y = 2*α.im-α.re := by
    have hr := congrArg re hα
    have hi := congrArg im hα
    simp [sqrtm3,sq] at hr hi
    omega
  have h : 3*α.norm*(x+y) = x^3+y^3 := by rw [norm_def,hx,hy];ring
  have hp : α.norm*(x+y)=z^3 := by linarith only [he,h]
  obtain ⟨⟨n,hn⟩, w, hw⟩ := Int.eq_pow_of_mul_eq_pow_odd hcα (by decide) hp
  have hn' : α * star α = (n : Eisenstein) ^ 3 := by rw [← cast_norm,hn,Int.cast_pow]
  obtain ⟨b, hb⟩ := exists_associated_pow_of_mul_eq_pow' hoc hn'
  have w3 := cube3 w
  obtain ⟨u,hu⟩ : 3 ∣ w := by omega
  rw [hu,mul_pow] at hw
  have ai : 3 ∣ α.im := by omega
  have ar : ¬3 ∣ α.re := by
    intro bad
    rw [cop3] at hc3
    obtain ⟨a,ha⟩ := bad
    obtain ⟨d,hd⟩ := ai
    have hz : 3 ∣ α.norm := by
      rw [norm_def,ha,hd]
      exact ⟨3*(a^2-a*d+d^2),by ring⟩
    omega
  obtain ⟨c,ec⟩ := removeUnit hb ai ar
  rw [ec,star_pow,IsCoprime.pow_iff (by decide) (by decide)] at hoc
  have cop := coprime_coord hoc
  have ef : x+y=9*(c.re * -c.im * (c.im-c.re)) := by
    rw [hx,hy,ec,imcube];ring
  refine ⟨c.re,-c.im,c.im-c.re,u,by ring,cop.neg_right,?_,?_,ef,by omega⟩
  · simpa [sub_eq_add_neg] using cop.add_mul_left_right (-1)
  · simpa [sub_eq_add_neg,add_comm] using cop.symm.neg_right.neg_left.add_mul_left_right (-1)

private lemma solveThree {r s t x y u : ℤ} (sum : r+s+t=0)
    (rs : IsCoprime r s) (rt : IsCoprime r t) (st : IsCoprime s t)
    (e : x+y=9*(r*s*t)) (f : r*s*t=3*u^3) (nz : x+y ≠ 0) (ht : 3 ∣ t) :
    ∃ a b c : ℤ, IsCoprime a b ∧ a+b ≠ 0 ∧ a^3+b^3=3*c^3 ∧
      (a+b).natAbs < (x+y).natAbs := by
  obtain ⟨d,rfl⟩ := ht
  have h : r*s*d = u^3 := by linarith only [f]
  have hr := rt.of_mul_right_right
  have hs := st.of_mul_right_right
  obtain ⟨⟨w,hw⟩,c,hc⟩ := Int.eq_pow_of_mul_eq_pow_odd (hr.mul_left hs) (by decide) h
  obtain ⟨⟨a,ha⟩,b,hb⟩ := Int.eq_pow_of_mul_eq_pow_odd rs (by decide) hw
  rw [ha,hb,IsCoprime.pow_iff (by decide) (by decide)] at rs
  have nn : r*s*(3*d) ≠ 0 := by intro z; rw [z,mul_zero] at e;contradiction
  have dn : d ≠ 0 := by intro z; rw [z,mul_zero,mul_zero] at nn;contradiction
  have nab : a+b ≠ 0 := by
    intro e
    rw [show a = -b by omega,neg_pow] at ha
    norm_num at ha
    omega
  have eq : a^3+b^3=3*(-c)^3 := by rw [neg_pow];norm_num;omega
  have ba : a.natAbs ≤ (r*s*(3*d)).natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr nn) (Int.natAbs_dvd_natAbs.mpr
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by rw [ha]; exact dvd_pow_self a (by decide)) _) _))
  have bb : b.natAbs ≤ (r*s*(3*d)).natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr nn) (Int.natAbs_dvd_natAbs.mpr
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by rw [hb]; exact dvd_pow_self b (by decide)) _) _))
  exact ⟨a,b,-c,rs,nab,eq,by omega⟩

public theorem no_three_multiple {x y z : ℤ} (hc : IsCoprime x y)
    (nz : x+y ≠ 0) (he : x^3+y^3=3*z^3) : False := by
  suffices h : ∀ m : ℕ, ∀ a b c : ℤ, (a+b).natAbs=m → IsCoprime a b → a+b ≠ 0 →
      a^3+b^3=3*c^3 → False from h _ x y z rfl hc nz he
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro a b c hm co ne eq
    obtain ⟨r,s,t,u,sum,rs,rt,st,e,f⟩ := transformThree co eq
    have ex : ∃ i j k : ℤ, IsCoprime i j ∧ i+j ≠ 0 ∧ i^3+j^3=3*k^3 ∧
        (i+j).natAbs < (a+b).natAbs := by
      have pr : Prime (3:ℤ) := Int.prime_ofNat_iff.mpr Nat.prime_three
      have hdiv : 3 ∣ r*s*t := by rw [f]; exact dvd_mul_right _ _
      rcases pr.dvd_or_dvd hdiv with h₁|h₁
      · rcases pr.dvd_or_dvd h₁ with hr|hs
        · rw [show r*s*t = s*t*r by ring] at e f
          exact solveThree (by omega) st rs.symm rt.symm e f ne hr
        · rw [show r*s*t = r*t*s by ring] at e f
          exact solveThree (by omega) rt rs st.symm e f ne hs
      · exact solveThree sum rs rt st e f ne h₁
    obtain ⟨i,j,k,c',n',e',l⟩ := ex
    exact ih _ (l.trans_eq hm) i j k rfl c' n' e'

end OAI.NumberTheory.Beal.QuarticCube.AP
#print axioms OAI.NumberTheory.Beal.QuarticCube.AP.no_three_multiple
