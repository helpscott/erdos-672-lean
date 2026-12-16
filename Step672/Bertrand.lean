import Step672.Rough

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Step672
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Spectral OAI.NumberTheory.Beal.Weighted
open OAI.NumberTheory.Transcendence.Arith NumberField Real
open scoped Matrix BigOperators

open Finset
namespace AP
variable (P : AP)

lemma term_in_total {p i : ℕ} (hp : p.Prime) (hi : i ≤ P.n)
    (h : p ∣ P.term i) : p ∈ P.base :=
  P.mem_base.mpr ⟨hp, h.trans (dvd_prod_of_mem P.term (mem_range.mpr (by omega)))⟩

/-- A prime at most n is represented in the progression unless it divides d. -/
lemma represented {p : ℕ} (hp : p.Prime) (hn : p ≤ P.n) (hd : ¬ p ∣ P.d) :
    p ∈ P.base := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  let u := ZMod.unitOfCoprime P.d (hp.coprime_iff_not_dvd.mpr hd).symm
  let i := (-(P.a : ZMod p) * (↑u⁻¹ : ZMod p))
  refine P.term_in_total hp (i.val_lt.le.trans hn) ?_
  rw [← ZMod.natCast_eq_zero_iff, term,Nat.cast_add,Nat.cast_mul,ZMod.natCast_zmod_val]
  have he : (P.d : ZMod p) = ↑u := (ZMod.coe_unitOfCoprime _ _).symm
  rw [he]
  simp [i, mul_assoc]

theorem big_odd {q : ℕ} (hw : P.IsPower q) (hq : 3 ≤ q) : P.BigFactor := by
  by_contra hb
  have hn := P.hn
  obtain ⟨p,hp,h1,h2⟩ := Nat.exists_prime_lt_and_le_two_mul (P.n/2) (by omega)
  have hp' : p ≤ P.n := by omega
  have htop : p^2 ≤ P.top := by
    by_cases hd : p ∣ P.d
    · have h := Nat.le_of_dvd P.hd hd
      unfold top term
      nlinarith [Nat.mul_le_mul hp' h]
    have h := P.represented hp hp' hd
    have he : 2 ≤ P.e p := by
      have h0 := P.e_pos h
      by_contra! he
      have := P.single_small hw h hq (by omega)
      omega
    exact (Nat.pow_le_pow_right hp.pos he).trans (P.prime_power_le _)
  have he : P.n^2 ≤ 4*P.top := by nlinarith [Nat.pow_le_pow_left (show P.n ≤ 2*p by omega) 2]
  have hf := Nat.pow_le_pow_left he 2
  nlinarith only [hf,P.top_small hb,
    mul_lt_mul_of_pos_right (show 16 < P.n by omega) (pow_pos P.n_pos 3)]

lemma total_one (hd : P.d = 1) : P.total = P.a.ascFactorial (P.n+1) := by
  simp [total,term,hd,Nat.ascFactorial_eq_prod_range]

lemma first_large (hd : P.d = 1) (hw : P.IsPower 2) : P.n < P.a := by
  by_contra! ha
  have hn := P.hn
  have ha' := P.ha
  have htop : P.top = P.a + P.n := by simp [top,term,hd]
  obtain ⟨p,hp,h1,h2⟩ := Nat.exists_prime_lt_and_le_two_mul (P.top/2) (by omega)
  have hmem := P.term_in_total hp (show p - P.a ≤ P.n by omega)
    (by rw [term,hd,mul_one,Nat.add_sub_of_le (by omega : P.a ≤ p)])
  have hdiv : P.total ∣ P.top.factorial := by
    rw [P.total_one hd]
    refine ⟨(P.a-1).factorial,?_⟩
    have hh := Nat.factorial_mul_ascFactorial (P.a-1) (P.n+1)
    rw [show P.a-1+1 = P.a by omega, show P.a-1+(P.n+1) = P.top by omega, mul_comm] at hh
    exact hh.symm
  have hle := (Nat.factorization_le_iff_dvd P.total_pos.ne' (Nat.factorial_ne_zero P.top)).mpr hdiv p
  have h3 : 2 ≤ P.top.factorial.factorization p := (P.vf_lower hw hmem).trans hle
  have h4 : P.top < p^2 := by nlinarith [hp.two_le,show P.top < 2*p by omega]
  rw [Nat.factorization_factorial hp (Nat.log_lt_of_lt_pow P.top_pos.ne' h4),
    show Ico (1:ℕ) 2 = {1} by decide, sum_singleton,pow_one] at h3
  exact (Nat.div_lt_iff_lt_mul hp.pos |>.mpr (by omega : P.top < 2*p)).not_ge h3

lemma first_large_two (hd : P.d = 2) (hb : ¬ P.BigFactor) : P.n < P.a := by
  by_contra! ha
  obtain ⟨p,hp,h1,h2⟩ := Nat.exists_prime_lt_and_le_two_mul P.n P.n_pos.ne'
  have hn := P.hn
  have he := Nat.odd_iff.mp (Nat.coprime_two_right.mp (hd ▸ P.cop))
  have he' := hp.eq_two_or_odd
  have hmem := P.term_in_total hp (show (p-P.a)/2 ≤ P.n by omega)
    (by rw [term,hd,show P.a+(p-P.a)/2*2 = p by omega])
  exact hb ⟨p,hmem,h1⟩

lemma square_min_total (hw : P.IsPower 2) (hb : ¬P.BigFactor) :
    P.n.factorial * 3^P.n ≤ P.total := by
  by_cases hd : P.d = 1
  · have h := P.first_large hd hw
    have h0 : 4^P.n ≤ P.n * (P.n+P.n).choose P.n :=
      by simpa only [Nat.centralBinom,two_mul] using
        (Nat.four_pow_lt_mul_centralBinom P.n (by linarith [P.hn])).le
    have hh : (P.n+1).ascFactorial P.n ≤ P.a.ascFactorial P.n := by
      rw [Nat.ascFactorial_eq_prod_range,Nat.ascFactorial_eq_prod_range]
      exact prod_le_prod (fun i _ => Nat.add_le_add_right h _)
    rw [P.total_one hd,Nat.ascFactorial_succ]
    calc
      _ ≤ P.n.factorial * (P.n * (P.n+P.n).choose P.n) :=
        Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (by decide : 3 ≤ 4) _).trans h0)
      _ = P.n * (P.n+1).ascFactorial P.n := by rw [Nat.ascFactorial_eq_factorial_mul_choose]; ring
      _ ≤ _ := Nat.mul_le_mul (by omega) hh
  have htop : 3 * P.n ≤ P.top := by
    unfold top term
    by_cases hd' : P.d = 2
    · have := P.first_large_two hd' hb; rw [hd']; omega
    nlinarith [Nat.mul_le_mul_left P.n (show 3 ≤ P.d by have := P.hd; omega)]
  apply le_of_mul_le_mul_left _ (pow_pos P.n_pos P.n)
  apply le_trans _ P.elementary_product
  have h1 := Nat.mul_le_mul_left P.n.factorial (Nat.pow_le_pow_left htop P.n)
  rw [mul_pow] at h1
  convert h1 using 1
  ring

end AP
end Step672
