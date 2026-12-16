import Next672.High
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Next672
open Real Finset
namespace AP
variable (P : AP)

lemma vf_non_two (hn : P.n ≤ 33) {p : ℕ} (hp : p.Prime) (h3 : 3 ≤ p) :
    P.n.factorial.factorization p ≤ 15 := by
  have h : P.n < p^4 :=
    (show P.n < 3^4 by omega).trans_le (Nat.pow_le_pow_left h3 _)
  rw [Nat.factorization_factorial hp (Nat.log_lt_of_lt_pow P.n_pos.ne' h)]
  calc
    _ ≤ ∑ j ∈ Ico 1 4, 33 / 3^j := by
      apply sum_le_sum
      intro j _
      exact (Nat.div_le_div_right hn).trans (Nat.div_le_div_left
        (Nat.pow_le_pow_left h3 _) (by positivity))
    _ ≤ 15 := by decide

lemma vf_low_n (hn : P.n ≤ 17) :
    P.n.factorial.factorization 2 ≤ 16 := by
  have h : P.n < 2^5 := by omega
  rw [Nat.factorization_factorial Nat.prime_two (Nat.log_lt_of_lt_pow P.n_pos.ne' h)]
  exact le_trans (b := ∑ j ∈ Ico 1 5, 17 / 2^j)
    (sum_le_sum fun j _ => Nat.div_le_div_right hn) (by decide)

lemma odd_in_base : ∃ p ∈ P.base, 3 ≤ p := by
  have hn := P.hn
  have a := P.ha
  have d := P.hd
  obtain ⟨p,hp,h₁⟩ := Nat.exists_prime_and_dvd (show P.term 1 ≠ 1 by unfold term; omega)
  obtain ⟨r,hr,h₂⟩ := Nat.exists_prime_and_dvd (show P.term 2 ≠ 1 by unfold term; omega)
  by_cases h : 3 ≤ p
  · exact ⟨p,P.term_in_total hp (by omega) h₁,h⟩
  refine ⟨r,P.term_in_total hr (by omega) h₂,?_⟩
  by_contra! ha
  have e : p=r := by have := hp.two_le; have := hr.two_le; omega
  subst r
  exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,h₂,h₁⟩ (P.adjacent_cop 1)

lemma leader_odd {q p : ℕ} (hw : P.IsPower q) (hq : 23 ≤ q) (hn : P.n ≤ 33)
    (hp : p ∈ P.base) (h3 : 3 ≤ p) : 8 ≤ P.e p := by
  have h₁ := P.delete_bound hp
  have h₂ := P.vf_lower hw hp
  have h₃ := P.vf_non_two hn (P.prime _ hp) h3
  omega

lemma big_medium {q : ℕ} (hw : P.IsPower q) (hq : 23 ≤ q) (hn : P.n ≤ 33) :
    P.BigFactor := by
  obtain ⟨p,hp,h3⟩ := P.odd_in_base
  have top : 3^8 ≤ P.top :=
    (Nat.pow_le_pow_left h3 8).trans ((Nat.pow_le_pow_right (P.prime _ hp).pos
      (P.leader_odd hw hq hn hp h3)).trans (P.prime_power_le _))
  by_contra h
  have sub : P.base ⊆ (range (P.n+1)).filter Nat.Prime := by
    intro p hp
    rw [mem_filter,mem_range]
    exact ⟨Nat.lt_succ_of_le (le_of_not_gt (fun hn => h ⟨p,hp,hn⟩)),P.prime _ hp⟩
  have pos : (0:ℝ) < P.n := by exact_mod_cast P.n_pos
  have low : ∀ (m : ℕ), P.n^m < P.top → (m:ℝ)*log P.n < P.ht := by
    intro m hv
    have h := log_lt_log (by positivity) (show (P.n:ℝ)^m < P.top by exact_mod_cast hv)
    rwa [log_pow] at h
  rcases le_or_gt P.n 7 with h7|h7
  · have b := (Nat.mul_le_mul_left 3 (card_le_card sub)).trans (prime_card_upto P.n P.hn hn)
    have b' : 3 * (P.base.card:ℝ) ≤ 2*(P.n:ℝ) := by exact_mod_cast b
    have l := low 3 ((Nat.pow_le_pow_left h7 3).trans_lt (lt_of_lt_of_le (by decide) top))
    norm_num at l
    linarith only [P.card_lower, mul_le_mul_of_nonneg_right b' P.ht_pos.le,
      mul_lt_mul_of_pos_left l pos]
  · have count : ∀ n : Fin 34, 8 ≤ n.val →
        2 * ((range (n.val+1)).filter Nat.Prime).card ≤ n.val := by decide +kernel
    have b : 2*P.base.card ≤ P.n :=
      (Nat.mul_le_mul_left 2 (card_le_card sub)).trans (count ⟨P.n,by omega⟩ (by simp;omega))
    have b' : 2 * (P.base.card:ℝ) ≤ P.n := by exact_mod_cast b
    have l := low 2 ((Nat.pow_le_pow_left hn 2).trans_lt (lt_of_lt_of_le (by decide) top))
    norm_num at l
    linarith only [P.card_lower, mul_le_mul_of_nonneg_right b' P.ht_pos.le,
      mul_lt_mul_of_pos_left l pos]
end AP
end Next672
#print axioms Next672.AP.big_medium
