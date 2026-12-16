import Step672.Power
import Mathlib.NumberTheory.Bertrand

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Step672
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Spectral OAI.NumberTheory.Beal.Weighted
open OAI.NumberTheory.Transcendence.Arith NumberField Real
open scoped Matrix BigOperators

open Finset

lemma prime_card_bound {n : ℕ} (hn : 34 ≤ n) : 3 * (Nat.primesLE n).card ≤ n := by
  by_cases h : 60 ≤ n
  · rw [Nat.primesLE_card_eq_primeCounting]
    have b := Nat.primeCounting_add_le (a:=6) (k:=60) (by decide) (by decide) (n-60)
    rw [Nat.add_sub_of_le h, show Nat.primeCounting 60 = 17 by decide +kernel,
      show Nat.totient 6 = 2 by decide +kernel] at b
    omega
  · have hf : ∀ m : Fin 60, 34 ≤ (m:ℕ) → 3 * (Nat.primesLE m).card ≤ (m:ℕ) := by
      decide +kernel
    exact hf ⟨n,by omega⟩ hn

namespace AP
variable (P : AP)
lemma card_small (hb : ¬P.BigFactor) : 3*P.base.card ≤ P.n := by
  refine le_trans (Nat.mul_le_mul_left 3 (card_le_card ?_)) (prime_card_bound P.hn)
  exact fun p hp => Nat.mem_primesLE.mpr ⟨le_of_not_gt (fun h => hb ⟨p,hp,h⟩),P.prime p hp⟩

lemma top_small (hb : ¬P.BigFactor) : P.top^2 ≤ P.n^3 := by
  have hn : (0:ℝ) < P.n := by exact_mod_cast P.n_pos
  have hh : (3:ℝ)*P.base.card ≤ P.n := by exact_mod_cast P.card_small hb
  have hl : (2:ℝ)*P.ht ≤ 3*log P.n := by
    apply le_of_mul_le_mul_left _ hn
    linarith only [P.card_lower,mul_le_mul_of_nonneg_right hh P.ht_pos.le]
  have htop := P.top_pos
  have h : (P.top:ℝ)^2 ≤ (P.n:ℝ)^3 := by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_pow,Real.log_pow]
    norm_num
    exact hl
  exact_mod_cast h

end AP
end Step672
