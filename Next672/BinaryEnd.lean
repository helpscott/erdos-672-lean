import Next672.Binary

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
namespace Next672

variable {q : ℕ}

lemma abs_case {a b c : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (ne : a ≠ b) (eq : a+b=2*c) :
    (0<b.natAbs ∧ b.natAbs<a.natAbs ∧
      (a.natAbs+b.natAbs=2*c.natAbs ∨ a.natAbs=b.natAbs+2*c.natAbs)) ∨
    (0<a.natAbs ∧ a.natAbs<b.natAbs ∧
      (b.natAbs+a.natAbs=2*c.natAbs ∨ b.natAbs=a.natAbs+2*c.natAbs)) := by
  omega

theorem triple_of_bounded (hq : PrimeWindow q) (ho : Odd q) (bound : NoBounded q) : NoTriple q := by
  intro x y z hx hy hz n e
  have q2 : 2 ≤ q := by unfold PrimeWindow at hq;omega
  have ne : x ≠ y := by intro h;exact n (by rw [h])
  obtain ⟨a,b,c,co,ap,bp,cp,he,nae,_⟩ :=
    primitive_reduction Nat.prime_two q2 hx hy hz (by norm_num;exact e)
  norm_num at he
  have neq : a^q ≠ b^q := ho.strictMono_pow.injective.ne (nae ne)
  have t := abs_case (pow_ne_zero q ap) (pow_ne_zero q bp) (pow_ne_zero q cp) neq he
  simp only [Int.natAbs_pow] at t
  rw [Int.isCoprime_iff_nat_coprime] at co
  rcases t with ⟨_,h,g⟩|⟨_,h,g⟩
  · have h' : b.natAbs < a.natAbs :=
      lt_of_not_ge fun m => h.not_ge (Nat.pow_le_pow_left m _)
    exact rule_two hq bound (Int.natAbs_pos.mpr bp) h' co (z:=c.natAbs) g
  · have h' : a.natAbs < b.natAbs :=
      lt_of_not_ge fun m => h.not_ge (Nat.pow_le_pow_left m _)
    exact rule_two hq bound (Int.natAbs_pos.mpr ap) h' co.symm (z:=c.natAbs) g

lemma cancel_scaled {a x y z : ℕ} (hq : PrimeWindow q) (bound : NoBounded q)
    (ha : Coeff a) (hy : 0<y) (hxy : y<x) (eq : EqScaled q a x y z) : False := by
  let g := x.gcd y
  let X := x/g
  let Y := y/g
  have gp : 0<g := Nat.gcd_pos_of_pos_right _ hy
  have ex : g*X=x := Nat.mul_div_cancel' (Nat.gcd_dvd_left x y)
  have ey : g*Y=y := Nat.mul_div_cancel' (Nat.gcd_dvd_right x y)
  have cp : X.Coprime Y := Nat.coprime_div_gcd_div_gcd gp
  have yp : 0<Y := Nat.pos_of_mul_pos_left (ey.symm ▸ hy : 0<g*Y)
  have ly : Y<X := Nat.lt_of_mul_lt_mul_left (by rwa [ex,ey] : g*Y<g*X)
  have qn : q ≠ 0 := by unfold PrimeWindow at hq;omega
  unfold EqScaled at eq
  have e : g^q*(a*X^q) = g^q*(a*Y^q)+z^q := by
    rw [mul_left_comm (g^q) a,mul_left_comm (g^q) a,←mul_pow,←mul_pow,ex,ey];exact eq
  have d : g^q ∣ z^q := (Nat.dvd_add_right (dvd_mul_right _ _)).mp
    (show g^q ∣ g^q*(a*Y^q)+z^q by rw [←e];exact dvd_mul_right _ _)
  obtain ⟨Z,ez⟩ := (Nat.pow_dvd_pow_iff qn).mp d
  rw [ez,mul_pow,←mul_add] at e
  exact rule_scaled hq bound ha yp ly cp (z:=Z) (Nat.mul_left_cancel (pow_pos gp _) e)

theorem scaled_of_bounded (hq : PrimeWindow q) (ho : Odd q) (bound : NoBounded q) :
    NoScaled q := by
  intro a ha x y z hy hxy e
  have p := ho.pow_pos_iff.mp hy
  have l : y<x := ho.strictMono_pow.lt_iff_lt.mp hxy
  have zp : 0<z := ho.pow_pos_iff.mp
    (by rw [←e]; have hh := ha.pos;exact mul_pos (by positivity) (sub_pos.mpr hxy))
  have eq : EqScaled q a x.toNat y.toNat z.toNat := by
    unfold EqScaled
    have ex : (a:ℤ)*(x.toNat:ℤ)^q =
        (a:ℤ)*(y.toNat:ℤ)^q+(z.toNat:ℤ)^q := by
      rw [Int.toNat_of_nonneg (by omega),Int.toNat_of_nonneg p.le,Int.toNat_of_nonneg zp.le,←e]
      ring
    exact_mod_cast ex
  exact cancel_scaled hq bound ha (by omega) (by omega) eq

theorem AP.binary_end (P : AP) {t : ℕ} (hw : P.IsPower q) (hp : P.Pattern q t)
    (hq : PrimeWindow q) (ho : Odd q) (bound : NoBounded q) : False :=
  P.odd_pattern hw hp (by unfold PrimeWindow at hq;omega) ho (triple_of_bounded hq ho bound)
    (scaled_of_bounded hq ho bound)
end Next672
#print axioms Next672.AP.binary_end
