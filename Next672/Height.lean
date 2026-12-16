import Next672.Cover
import Next672.Rational

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace Next672
open Real Finset
namespace AP
variable (P : AP)


lemma prime_card_upto (n : ℕ) (lo : 3 ≤ n) (hi : n ≤ 33) :
    3 * ((range (n+1)).filter Nat.Prime).card ≤ 2*n := by
  have h : ∀ j : Fin 34, 3 ≤ j.val →
      3 * ((range (j.val+1)).filter Nat.Prime).card ≤ 2*j.val := by decide +kernel
  exact h ⟨n,by omega⟩ lo

lemma height_hi {q : ℕ} (hw : P.IsPower q) (hq : 53 ≤ q)
    (hn : P.n ≤ 33) : 3*log P.n < P.ht := by
  have h1 : 1 < P.term 1 := by simp [term]; have := P.hd; have := P.ha; omega
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd h1.ne'
  have hf := P.term_in_total hp (show 1 ≤ P.n by have := P.hn; omega) hd
  have pow : P.n^3 < P.top := by
    calc
      _ ≤ 33^3 := Nat.pow_le_pow_left hn _
      _ < 2^22 := by decide
      _ ≤ p^22 := Nat.pow_le_pow_left hp.two_le _
      _ ≤ p ^ P.e p := Nat.pow_le_pow_right hp.pos (P.max_high hw hq hn hf)
      _ ≤ _ := P.prime_power_le _
  have hh : (P.n:ℝ)^3 < P.top := by exact_mod_cast pow
  have := P.n_pos
  have lg := log_lt_log (by positivity) hh
  rw [log_pow] at lg
  norm_num at lg
  exact lg

lemma big_high {q : ℕ} (hw : P.IsPower q) (hq : 53 ≤ q)
    (hn : P.n ≤ 33) : P.BigFactor := by
  by_contra h
  have sub : P.base ⊆ (range (P.n+1)).filter Nat.Prime := by
    intro p hp
    rw [mem_filter,mem_range]
    exact ⟨Nat.lt_succ_of_le (le_of_not_gt (fun hn => h ⟨p,hp,hn⟩)),P.prime _ hp⟩
  have bound : 3 * P.base.card ≤ 2*P.n :=
    (Nat.mul_le_mul_left _ (card_le_card sub)).trans (prime_card_upto P.n P.hn hn)
  have realb : 3 * (P.base.card:ℝ) ≤ 2*(P.n:ℝ) := by exact_mod_cast bound
  have npos : 0 < (P.n:ℝ) := by exact_mod_cast P.n_pos
  linarith only [P.card_lower, mul_le_mul_of_nonneg_right realb P.ht_pos.le,
    mul_lt_mul_of_pos_left (P.height_hi hw hq hn) npos]

lemma strong_height {q : ℕ} (hw : P.IsPower q) (hq : 53 ≤ q)
    (hn : P.n ≤ 33) : 53*log P.n < P.ht ∧ 73 < P.ht := by
  have hb := P.big_high hw hq hn
  constructor
  · exact lt_of_le_of_lt
      (mul_le_mul_of_nonneg_right (show (53:ℝ) ≤ q by exact_mod_cast hq) (log_natCast_nonneg P.n))
      (P.ht_gt hw hb (by omega))
  · obtain ⟨p,hp,hpn⟩ := hb
    have he : 4 ^ 53 ≤ P.top :=
      (Nat.pow_le_pow_left (show 4 ≤ p from by have := P.hn; omega) 53).trans
        ((Nat.pow_le_pow_right (P.prime _ hp).pos hq).trans (P.large_factor_pow hw hp hpn))
    have hm : (2:ℝ)^106 ≤ P.top := by
      exact_mod_cast (show 2^106 ≤ P.top from (show 2^106 = 4^53 by decide) ▸ he)
    have h := log_le_log (by positivity) hm
    rw [log_pow] at h
    norm_num at h
    unfold ht
    linarith only [h, log_two_gt_d9]

end AP
end Next672
