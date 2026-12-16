import Next672.MediumCert
import Next672.Columns

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4600000
namespace Next672
open Real Finset
namespace AP
variable (P : AP)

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


lemma odd_test {n : ℕ} (l : 10≤n) (u : n≤37) :
    ∃ p : ℕ, p.Prime ∧ p≤n ∧ n<2*p ∧
      n^n < p^(2*(n-((range (n+1)).filter Nat.Prime).card)) := by
  have pass : ∀ i : Fin 38, 10≤ i.val → ∃ p : Fin 38,
      p.val.Prime ∧ p.val≤ i.val ∧ i.val < 2*p.val ∧
      i.val^i.val < p.val^(2*(i.val-((range (i.val+1)).filter Nat.Prime).card)) :=
    by decide +kernel
  obtain ⟨p,h⟩ := pass ⟨n,by omega⟩ l
  exact ⟨p,h⟩

theorem big_tier {q : ℕ} (hw : P.IsPower q) (hq : 3 ≤ q)
    (l : 10 ≤ P.n) (u : P.n ≤ 37) : P.BigFactor := by
  by_contra hb
  obtain ⟨p,hp,hp',h₁,h₂⟩ := odd_test l u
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
  have sub : P.base ⊆ (range (P.n+1)).filter Nat.Prime := by
    intro r hr
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
      (le_of_not_gt (fun g => hb ⟨r,hr,g⟩))),P.prime r hr⟩
  have e : P.n^P.n < P.top^(P.n-P.base.card) := by
    apply h₂.trans_le
    rw [pow_mul]
    exact (Nat.pow_le_pow_left htop _).trans
      (Nat.pow_le_pow_right P.top_pos (Nat.sub_le_sub_left (card_le_card sub) P.n))
  have le : P.base.card ≤ P.n := by
    by_contra! bad
    rw [Nat.sub_eq_zero_of_le bad.le,pow_zero] at e
    exact (Nat.not_lt_of_ge (Nat.pow_pos P.n_pos)) e
  have a := log_lt_log (by positivity : (0:ℝ)<(P.n:ℝ)^P.n)
    (show (P.n:ℝ)^P.n < (P.top:ℝ)^(P.n-P.base.card) by exact_mod_cast e)
  rw [log_pow,log_pow,Nat.cast_sub le] at a
  have t := P.card_lower
  unfold ht at t
  linarith only [t,a]
end AP
end Next672
#print axioms Next672.AP.big_tier
