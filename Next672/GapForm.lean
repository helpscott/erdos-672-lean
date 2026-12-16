import Next672.GapBits
import Next672.Binary

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Next672.Gap
variable {q a p d x z u v : ℕ}

lemma split_sum (hq : q=5 ∨ q=7) (x d : ℤ) :
    ∃ g : ℤ, x^q+(d-x)^q = d*((q:ℤ)*x^(q-1)+d*g) := by
  rcases hq with rfl|rfl
  · refine ⟨d^3-5*d^2*x+10*d*x^2-10*x^3,?_⟩
    norm_num;ring
  · refine ⟨d^5-7*d^4*x+21*d^3*x^2-35*d^2*x^3+35*d*x^4-21*x^5,?_⟩
    norm_num;ring

lemma primes_of_small (pr : p.Prime) (h : p ∣ 960) : p=2 ∨ p=3 ∨ p=5 := by
  rw [show 960=2^6*(3*5) by decide,pr.dvd_mul,pr.dvd_mul] at h
  rcases h with h|h|h
  · exact .inl ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (pr.dvd_of_dvd_pow h))
  · exact .inr (.inl ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_three).mp h))
  · exact .inr (.inr ((Nat.prime_dvd_prime_iff_eq pr (by decide : Nat.Prime 5)).mp h))

lemma small_inj (hp : p=2 ∨ p=3 ∨ p=5) (hq : q=5 ∨ q=7) :
    ∀ x d : ZMod p, x^q+(d-x)^q=0 → d=0 := by
  rcases hp with rfl|rfl|rfl <;> rcases hq with rfl|rfl <;> decide +kernel

lemma absorb (hq : q=5 ∨ q=7) (ha : a ∣ 960) (g : ℤ)
    (e : (x:ℤ)^q+((d:ℤ)-x)^q=(d:ℤ)*((q:ℤ)*(x:ℤ)^(q-1)+(d:ℤ)*g))
    (cop : x.Coprime d) (pr : p.Prime) (div : p ∣ a*d)
    (div' : p ∣ ((q:ℤ)*(x:ℤ)^(q-1)+(d:ℤ)*g).natAbs) : p=q := by
  have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (Int.natCast_dvd.mpr div')
  push_cast at h
  have pd : p ∣ d := by
    rcases pr.dvd_mul.mp div with pa|pd
    · have hp := primes_of_small pr (pa.trans ha)
      have t := congrArg (fun i : ℤ => (i:ZMod p)) e
      push_cast at t
      rw [h,mul_zero] at t
      exact (ZMod.natCast_eq_zero_iff _ _).mp (small_inj hp hq _ _ t)
    · exact pd
  rw [(ZMod.natCast_eq_zero_iff _ _).mpr pd,zero_mul,add_zero] at h
  have dv : p ∣ q*x^(q-1) := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rwa [Nat.cast_mul,Nat.cast_pow]
  rcases pr.dvd_mul.mp dv with pq|px
  · exact (Nat.prime_dvd_prime_iff_eq pr (by rcases hq with rfl|rfl <;> decide : q.Prime)).mp pq
  · exact False.elim ((Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨p,pr,pr.dvd_of_dvd_pow px,pd⟩) cop)

lemma extract (hq : q.Prime) (hu : 0<u) (hz : 0<z) (eq : u*v=z^q)
    (h : ∀ p : ℕ, p.Prime → p ∣ u → p ∣ v → p=q) :
    ∃ i w : ℕ, i<q ∧ u=q^i*w^q := by
  let i := u.factorization q % q
  refine ⟨i,?_⟩
  have ev : 0<v := Nat.pos_of_mul_pos_left (show 0<u*v by rw [eq];exact pow_pos hz _)
  have c (p : ℕ) (pr : p.Prime) : (q^i).factorization p = u.factorization p%q := by
    rw [hq.factorization_pow]
    by_cases he : p=q
    · rw [he,Finsupp.single_eq_same]
    rw [Finsupp.single_eq_of_ne he]
    by_cases pd : p ∣ u
    · have pn : ¬p ∣ v := fun a => he (h p pr pd a)
      have r := congrArg (fun y : ℕ => y.factorization p) eq
      change (u*v).factorization p=(z^q).factorization p at r
      rw [Nat.factorization_mul hu.ne' ev.ne',Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd pn,add_zero,Nat.factorization_pow,
        Finsupp.smul_apply,smul_eq_mul] at r
      rw [r,Nat.mul_mod_right]
    · rw [Nat.factorization_eq_zero_of_not_dvd pd,Nat.zero_mod]
  obtain ⟨w,hw⟩ := scaled_by_partial hu (pow_pos hq.pos _) c
  exact ⟨w,Nat.mod_lt _ hq.pos,hw⟩

lemma form (hq : q=5 ∨ q=7) (ha : a ∣ 960) (ap : 0<a) (dp : 0<d)
    (cop : x.Coprime d) (zp : 0<z)
    (e : (a:ℤ)*((x:ℤ)^q+((d:ℤ)-x)^q)=(z:ℤ)^q) :
    ∃ i w : ℕ, i<q ∧ a*d=q^i*w^q := by
  obtain ⟨g,he⟩ := split_sum hq (x:ℤ) (d:ℤ)
  rw [he,←mul_assoc] at e
  have ee := congrArg Int.natAbs e
  simp only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] at ee
  exact extract (by rcases hq with rfl|rfl <;> decide) (mul_pos ap dp) zp ee
    (fun _ => absorb hq ha g he cop)
end Next672.Gap
#print axioms Next672.Gap.form
