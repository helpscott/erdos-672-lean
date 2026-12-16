import Next672.AnchorEnd
import Next672.OddHeight
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace Next672

variable {q x y z a T U V : ℕ}

def PrimeWindow (q : ℕ) := q=5 ∨ 7≤q
def EqTwo (q x y z : ℕ) :=
  x^q+y^q = 2*z^q ∨ x^q = y^q + 2*z^q
def EqScaled (q a x y z : ℕ) := a*x^q = a*y^q + z^q
def NoBounded (q : ℕ) : Prop :=
  ∀ x y z : ℕ, 0<y → y<x → x^q < 2^(exponentBound q) →
    ¬EqTwo q x y z ∧ ∀ a : ℕ, Coeff a → ¬EqScaled q a x y z

lemma Coeff.pos (h : Coeff a) : 0<a := by unfold Coeff at h;omega

lemma Coeff.odd_val (h : Coeff a) (p : Nat.Primes) (hp : p.val ≠ 2) :
    a.factorization p.val ≤ 1 := by
  have d : a ∣ 240 := by
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have m := (Nat.factorization_le_iff_dvd h.pos.ne' (by decide : 240≠0)).mpr d p.val
  have eq : (240:ℕ).factorization p.val =
      (if p.val=3 then 1 else 0) + (if p.val=5 then 1 else 0) := by
    rw [show (240:ℕ)=2^4*(3*5) by decide,Nat.factorization_mul (by decide : 2^4≠0)
      (by decide : 3*5≠0),Nat.factorization_mul (by decide : 3≠0) (by decide : 5≠0),
      Nat.prime_two.factorization_pow,Nat.prime_three.factorization,
      (by decide : Nat.Prime 5).factorization,Finsupp.add_apply,Finsupp.add_apply,
      Finsupp.single_eq_of_ne hp,zero_add,Finsupp.single_apply,Finsupp.single_apply]
    simp only [eq_comm]
  split_ifs at eq <;> omega

lemma scaled_cost (ha : Coeff a) (hv : 0<V) (h : a*V=z^q) :
    WeakCover (q-1) V 2 := by
  intro p
  by_cases he : p.val=2
  · right;right;rw [he,Nat.prime_two.factorization,Finsupp.single_eq_same]
  have e := congrArg (fun i : ℕ => i.factorization p.val) h
  change (a*V).factorization p.val = (z^q).factorization p.val at e
  rw [Nat.factorization_mul ha.pos.ne' hv.ne',Nat.factorization_pow,Finsupp.add_apply,
    Finsupp.smul_apply,smul_eq_mul] at e
  have m := ha.odd_val p he
  by_cases h' : z.factorization p.val=0
  · rw [h',mul_zero] at e;omega
  · have := Nat.le_mul_of_pos_right q (Nat.pos_of_ne_zero h')
    omega

lemma twice_cost : WeakCover (q-1) (2*z^q) 2 := by
  intro p
  by_cases he : p.val=2
  · right;right;rw [he,Nat.prime_two.factorization,Finsupp.single_eq_same]
  by_cases zn : z^q=0
  · right;left;simp [zn]
  rw [Nat.factorization_mul (by decide : 2 ≠ 0) zn,Nat.factorization_pow,
    Nat.prime_two.factorization,Finsupp.add_apply,Finsupp.single_eq_of_ne he,
    zero_add,Finsupp.smul_apply,smul_eq_mul]
  by_cases h' : z.factorization p.val=0
  · simp [h']
  · have := Nat.le_mul_of_pos_right q (Nat.pos_of_ne_zero h')
    omega

lemma cmp_bounds (hq : PrimeWindow q) (hy : 0<y) (hxy : y<x) (cop : x.Coprime y)
    (hv : 0<V) (hv' : V=x^q+y^q ∨ x^q=y^q+V) (cost : WeakCover (q-1) V 2) :
    x^q < 2^(exponentBound q) := by
  have hp : 0<q := by unfold PrimeWindow at hq;omega
  have hx : 0<x := by omega
  have yl := Nat.pow_lt_pow_left hxy hp.ne'
  have cc : (y^q).Coprime (x^q) := (cop.symm.pow_left q).pow_right q
  have c : (y^q).Coprime V := by
    rcases hv' with e|e
    · rw [e,Nat.add_comm,Nat.coprime_self_add_right];exact cc
    · rwa [e,Nat.coprime_self_add_right] at cc
  have v : V≤2*x^q := by omega
  rcases hv' with e|e
  · exact two_powers hx hy hv hq yl.le v c (X:=-(↑(y^q):ℤ)) (Y:=-(V:ℤ))
      (by simp) (by simp) (by omega) cost
  · exact two_powers hx hy hv hq yl.le v c (X:=(↑(y^q):ℤ)) (Y:=-(V:ℤ))
      (by simp) (by simp) (by omega) cost

lemma rule_two (hq : PrimeWindow q) (bound : NoBounded q) (hy : 0<y) (hxy : y<x)
    (cop : x.Coprime y) (eq : EqTwo q x y z) : False := by
  have hp : 0<q := by unfold PrimeWindow at hq;omega
  have e := Nat.pow_lt_pow_left hxy hp.ne'
  have b : x^q < 2^(exponentBound q) := by
    apply cmp_bounds hq hy hxy cop (V:=2*z^q) _ _ twice_cost
    all_goals unfold EqTwo at eq;omega
  exact (bound x y z hy hxy b).1 eq

lemma rule_scaled (hq : PrimeWindow q) (bound : NoBounded q) (ha : Coeff a) (hy : 0<y)
    (hxy : y<x) (cop : x.Coprime y) (eq : EqScaled q a x y z) : False := by
  have hp : 0<q := by unfold PrimeWindow at hq;omega
  have e := Nat.pow_lt_pow_left hxy hp.ne'
  have e₁ : a*(x^q-y^q)=z^q := by
    rw [Nat.mul_sub];unfold EqScaled at eq;omega
  have b := cmp_bounds hq hy hxy cop (Nat.sub_pos_of_lt e) (.inr (by omega))
    (scaled_cost ha (by omega) e₁)
  exact (bound x y z hy hxy b).2 a ha eq

end Next672
#print axioms Next672.rule_scaled
#print axioms Next672.rule_two
