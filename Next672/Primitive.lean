import Next672.TripleCube
import Next672.Columns
/-! Removing common divisors from diagonal equations of odd degree. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace Next672
open OAI.NumberTheory.Beal.QuarticCube.AP

lemma divide_power {g z m q : ℕ} (hg : 0 < g) (hz : 0 < z) (hp : m.Prime)
    (hq : 2 ≤ q) (h : g^q ∣ m*z^q) : g ∣ z := by
  rw [←Nat.factorization_le_iff_dvd hg.ne' hz.ne']
  intro p
  have a := (Nat.factorization_le_iff_dvd (pow_ne_zero q hg.ne')
    (Nat.mul_ne_zero hp.ne_zero (pow_ne_zero q hz.ne'))).mpr h p
  rw [Nat.factorization_pow,Nat.factorization_mul hp.ne_zero (pow_ne_zero q hz.ne'),
    hp.factorization,Nat.factorization_pow,Finsupp.add_apply,Finsupp.smul_apply,
    Finsupp.smul_apply,smul_eq_mul,smul_eq_mul,Finsupp.single_apply] at a
  by_contra! e
  have b := Nat.mul_le_mul_left q (show z.factorization p + 1 ≤ g.factorization p by omega)
  rw [Nat.mul_add,Nat.mul_one] at b
  split at a <;> omega

lemma primitive_reduction {m q : ℕ} (hp : m.Prime) (hq : 2 ≤ q)
    {x y z : ℤ} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (he : x^q+y^q=m*z^q) :
    ∃ a b c : ℤ, IsCoprime a b ∧ a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧
      a^q+b^q=m*c^q ∧ (x ≠ y → a ≠ b) ∧ (x+y ≠ 0 → a+b ≠ 0) := by
  let g := x.gcd y
  have gp : 0 < g := Int.gcd_pos_of_ne_zero_left y hx
  obtain ⟨a,ha⟩ : (g:ℤ) ∣ x := Int.gcd_dvd_left _ _
  obtain ⟨b,hb⟩ : (g:ℤ) ∣ y := Int.gcd_dvd_right _ _
  have gd : (g:ℤ)^q ∣ (m:ℤ)*z^q := by
    rw [←he,ha,hb,mul_pow,mul_pow,←mul_add]
    exact dvd_mul_right _ _
  have ge := Int.natAbs_dvd_natAbs.mpr gd
  rw [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_pow,Int.natAbs_natCast,Int.natAbs_natCast] at ge
  obtain ⟨c,hc⟩ := Int.natCast_dvd.mpr (divide_power gp (Int.natAbs_pos.mpr hz) hp hq ge)
  have cop : IsCoprime a b := by
    have eg : g = x.natAbs.gcd y.natAbs := rfl
    rw [ha,hb,Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast,Nat.gcd_mul_left] at eg
    rw [Int.isCoprime_iff_nat_coprime,Nat.coprime_iff_gcd_eq_one]
    apply Nat.mul_left_cancel gp
    rw [←eg,Nat.mul_one]
  have eq : a^q+b^q=(m:ℤ)*c^q := by
    rw [ha,hb,hc,mul_pow,mul_pow,mul_pow,←mul_add,mul_left_comm (m:ℤ)] at he
    exact mul_left_cancel₀ (pow_ne_zero q (by exact_mod_cast gp.ne' : (g:ℤ)≠0)) he
  refine ⟨a,b,c,cop,?_,?_,?_,eq,?_,?_⟩
  · intro e;rw [e,mul_zero] at ha;contradiction
  · intro e;rw [e,mul_zero] at hb;contradiction
  · intro e;rw [e,mul_zero] at hc;contradiction
  · intro h e;apply h;rw [ha,hb,e]
  · intro h e;apply h;rw [ha,hb,←mul_add,e,mul_zero]

def NoTriple (q : ℕ) : Prop :=
  ∀ x y z : ℤ, x≠0 → y≠0 → z≠0 → x^q ≠ y^q → x^q+y^q = 2*z^q → False

theorem no_cube_ap : NoTriple 3 := by
  intro x y z hx hy hz hn he
  obtain ⟨a,b,c,co,_,_,_,eq,ne,nz⟩ :=
    primitive_reduction Nat.prime_two (by decide : 2 ≤ 3) hx hy hz (by norm_num;exact he)
  norm_num at eq
  apply no_three_cubes (ne (by intro h;apply hn;rw [h])) co (nz _) eq
  intro h
  rw [show x = -y by omega] at he
  have t : z^3 = 0 := by linarith only [he]
  exact pow_ne_zero 3 hz t

theorem no_triple_cube {x y z : ℤ} (hx : x≠0) (hy : y≠0) (hz : z≠0)
    (he : x^3+y^3=3*z^3) : False := by
  obtain ⟨a,b,c,co,_,_,_,eq,_,nz⟩ :=
    primitive_reduction Nat.prime_three (by decide : 2 ≤ 3) hx hy hz (by norm_num;exact he)
  norm_num at eq
  apply no_three_multiple co (nz _) eq
  intro h
  rw [show x = -y by omega] at he
  have t : z^3 = 0 := by linarith only [he]
  exact pow_ne_zero 3 hz t
end Next672
#print axioms Next672.no_cube_ap
#print axioms Next672.no_triple_cube
