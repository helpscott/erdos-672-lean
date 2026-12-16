import Next672.TierPoint
import Next672.TierBig
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4200000
namespace Next672
open Real Finset

namespace AP
variable (P : AP)

lemma minimal_height {q r m z : ℕ} (hw : P.IsPower q) (hb : P.BigFactor)
    (h : r≤q) (hr : 1≤r) (hm : m≤P.n) (hz : 1≤z)
    (count : r*((range z).filter Nat.Prime).card ≤ (r-1)*m) :
    (r:ℝ)*log z ≤ P.ht := by
  have l : (r:ℝ)*log P.n < P.ht :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by exact_mod_cast h) (log_natCast_nonneg _))
      (P.ht_gt hw hb (by omega))
  have v : (Nat.primesLE (z-1)).card < P.base.card := by
    rw [primes_eq _ hz]
    by_contra! b
    have e := (Nat.mul_le_mul_left r b).trans (count.trans (Nat.mul_le_mul_left _ hm))
    have f : (r:ℝ)*P.base.card ≤ (↑(r-1):ℝ)*P.n := by exact_mod_cast e
    rw [Nat.cast_sub hr,Nat.cast_one] at f
    have u₁ := mul_le_mul_of_nonneg_right f P.ht_pos.le
    have u₂ := mul_lt_mul_of_pos_left l (show (0:ℝ)<P.n by exact_mod_cast P.n_pos)
    have u₃ := mul_le_mul_of_nonneg_left P.card_lower (Nat.cast_nonneg (α:=ℝ) r)
    linarith only [u₁,u₂,u₃]
  exact le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h) (log_natCast_nonneg _))
      (P.rank_ht hw hb (by omega) hz v)

theorem tier_odd {q : ℕ} (hw : P.IsPower q) (hu : P.n≤37)
    (cases : (3≤q ∧ 29≤P.n) ∨ (5≤q ∧ 16≤P.n) ∨ (7≤q ∧ 14≤P.n) ∨
      (11≤q ∧ 13≤P.n) ∨ (13≤q ∧ 12≤P.n)) : False := by
  have hb := P.big_tier hw (by omega) (by omega) hu
  have h109 : (P.n:ℝ) ≤ 109 := by exact_mod_cast (show P.n≤109 by omega)
  have z37 : 3.60 < log 37 := by
    convert Step672.lower 37 18 5 (by norm_num) (by norm_num) (by norm_num) using 1
    norm_num
  have z41 : 3.70 < log 41 := by
    convert Step672.lower 41 37 10 (by norm_num) (by norm_num) (by norm_num) using 1
    norm_num
  rcases cases with ⟨h,m⟩|⟨h,m⟩|⟨h,m⟩|⟨h,m⟩|⟨h,m⟩
  · have z := P.minimal_height (z:=71) hw hb h (by decide) m (by decide) (by decide +kernel)
    have z71 : 4.26 < log 71 := by
      convert Step672.lower 71 213 50 (by norm_num) (by norm_num) (by norm_num) using 1
      norm_num
    norm_num at z
    have hl : 12.78 ≤ P.ht := by linarith
    apply P.room .cb hw h hb (by omega) (by omega) (by linarith)
    have v : log 29 ≤ 3.375 := by
      convert (Step672.upper 29 27 8 (by norm_num) (by norm_num) (by norm_num)).le using 1
      norm_num
    apply tier_point (m:=29) (s:=5.38) (u:=5.39) (by norm_num) (by exact_mod_cast m) h109
      _ _ _ _ _ _ v _ _ _ _ hl <;> norm_num [Tier.rate,Tier.save,Tier.cost]
  · have z := P.minimal_height (z:=41) hw hb h (by decide) m (by decide) (by decide +kernel)
    norm_num at z
    have hl : 18.5 ≤ P.ht := by linarith
    apply P.room .hi hw h hb (by omega) (by omega) (by linarith)
    have v : log 16 ≤ 2.78 := by
      rw [show (16:ℝ)=2^4 by norm_num,log_pow];norm_num;linarith [log_two_lt_d9]
    apply tier_point (m:=16) (s:=4) (u:=4) (by norm_num) (by exact_mod_cast m) h109
      _ _ _ _ _ _ v _ _ _ _ hl <;> norm_num [Tier.rate,Tier.save,Tier.cost]
  · have z := P.minimal_height (z:=41) hw hb h (by decide) m (by decide) (by decide +kernel)
    norm_num at z
    have hl : 25.9 ≤ P.ht := by linarith
    apply P.room .hi hw (by change 5≤q;omega) hb (by omega) (by omega) (by linarith)
    have v : log 14 ≤ 2.64 := by
      convert (Step672.upper 14 66 25 (by norm_num) (by norm_num) (by norm_num)).le using 1
      norm_num
    apply tier_point (m:=14) (s:=3.74) (u:=3.75) (by norm_num) (by exact_mod_cast m) h109
      _ _ _ _ _ _ v _ _ _ _ hl <;> norm_num [Tier.rate,Tier.save,Tier.cost]
  · have z := P.minimal_height (z:=37) hw hb h (by decide) m (by decide) (by decide +kernel)
    norm_num at z
    have hl : 39.6 ≤ P.ht := by linarith
    apply P.room .hi hw (by change 5≤q;omega) hb (by omega) (by omega) (by linarith)
    have v : log 13 ≤ 2.60 := by
      convert (Step672.upper 13 13 5 (by norm_num) (by norm_num) (by norm_num)).le using 1
      norm_num
    apply tier_point (m:=13) (s:=3.60) (u:=3.61) (by norm_num) (by exact_mod_cast m) h109
      _ _ _ _ _ _ v _ _ _ _ hl <;> norm_num [Tier.rate,Tier.save,Tier.cost]
  · have z := P.minimal_height (z:=37) hw hb h (by decide) m (by decide) (by decide +kernel)
    norm_num at z
    have hl : 46.8 ≤ P.ht := by linarith
    apply P.room .hi hw (by change 5≤q;omega) hb (by omega) (by omega) (by linarith)
    have v : log 12 ≤ 2.485 := by
      rw [show (12:ℝ)=3*2^2 by norm_num,log_mul (by norm_num) (by norm_num),log_pow]
      norm_num
      linarith [log_two_lt_d9,log_three_lt_d9]
    apply tier_point (m:=12) (s:=3.46) (u:=3.465) (by norm_num) (by exact_mod_cast m) h109
      _ _ _ _ _ _ v _ _ _ _ hl <;> norm_num [Tier.rate,Tier.save,Tier.cost]
end AP
end Next672
#print axioms Next672.AP.tier_odd
