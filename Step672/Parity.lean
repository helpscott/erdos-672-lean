import Step672.Power

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Step672
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Spectral OAI.NumberTheory.Beal.Weighted
open OAI.NumberTheory.Transcendence.Arith NumberField Real
open scoped Matrix BigOperators

open Finset
/-- Pull the square of a factorial out of n!, leaving at most n 2^n. -/
lemma factorial_split (n : ℕ) (hn : 0 < n) :
    ∃ c m : ℕ, 0 < c ∧ c ≤ n*2^n ∧ n.factorial = c*m.factorial^2 := by
  let m := n/2
  have hm : m+m = n ∨ m+m+1 = n := by unfold m; omega
  have hh : (m+m).factorial = (m+m).choose m * m.factorial^2 := by
    rw [sq,← mul_assoc,Nat.add_choose_mul_factorial_mul_factorial]
  rcases hm with h|h
  · refine ⟨(m+m).choose m,m,Nat.choose_pos (by omega),?_,h ▸ hh⟩
    exact (Nat.choose_le_two_pow _ _).trans (by rw [h]; exact Nat.le_mul_of_pos_left _ hn)
  · refine ⟨n * (m+m).choose m,m, Nat.mul_pos hn (Nat.choose_pos (by omega)), ?_,?_⟩
    · exact Nat.mul_le_mul_left n ((Nat.choose_le_two_pow _ _).trans
        (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))
    rw [← h,Nat.factorial_succ, hh, mul_assoc]

namespace AP
variable (P : AP)
lemma half_in_lcm {p : ℕ} (hp : p ∈ P.base) :
    P.e p / 2 ≤ (Nat.lcmUpto P.top.sqrt).factorization p := by
  have pr := P.prime _ hp
  rw [Nat.factorization_lcmUpto _ pr]
  apply Nat.le_log_of_pow_le pr.one_lt
  rw [Nat.le_sqrt, ← pow_add]
  exact (Nat.pow_le_pow_right pr.pos (by omega)).trans (P.prime_power_le p)

/-- Evenness of the total valuation buys a square-root cutoff for the lcm. -/
theorem parity_bound (hw : P.IsPower 2) :
    P.total ≤ P.n.factorial * (P.n * 2^P.n) * (Nat.lcmUpto P.top.sqrt)^2 := by
  obtain ⟨c,m,hc,hcl,hfac⟩ := factorial_split P.n P.n_pos
  have hf := Nat.factorial_pos P.n
  have hl := Nat.lcmUpto_pos P.top.sqrt
  have hdiv : P.total ∣ P.n.factorial * c * (Nat.lcmUpto P.top.sqrt)^2 := by
    refine (Nat.factorization_le_iff_dvd P.total_pos.ne' (by positivity)).mp ?_
    intro p
    by_cases hp : p ∈ P.base
    · obtain ⟨y,hy⟩ := hw
      have hv : P.total.factorization p = 2 * y.factorization p := by
        rw [hy,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
      have hm := Nat.factorial_ne_zero m
      have hc' : P.n.factorial.factorization p = c.factorization p + 2 * m.factorial.factorization p := by
        rw [hfac,Nat.factorization_mul hc.ne' (by positivity),Finsupp.add_apply,
          Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
      rw [Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
        Nat.factorization_mul hf.ne' hc.ne',Finsupp.add_apply,Nat.factorization_pow,
        Finsupp.smul_apply,smul_eq_mul]
      have := P.delete_bound hp
      have := P.half_in_lcm hp
      omega
    · have h0 : P.total.factorization p = 0 := by
        by_contra h
        exact hp (by rw [base,← Nat.support_factorization,Finsupp.mem_support_iff];exact h)
      rw [h0]; exact Nat.zero_le _
  exact (Nat.le_of_dvd (by positivity) hdiv).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hcl))

lemma square_log_bound (hw : P.IsPower 2) :
    log P.total ≤ log P.n.factorial + log P.n + (P.n:ℝ)*log 2 +
      2*log (Nat.lcmUpto P.top.sqrt) := by
  have hh := log_le_log (show (0:ℝ) < P.total by exact_mod_cast P.total_pos)
    (Nat.cast_le (α:=ℝ) |>.mpr (P.parity_bound hw))
  have := P.n_pos
  have := Nat.factorial_pos P.n
  have := Nat.lcmUpto_pos P.top.sqrt
  push_cast at hh
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_pow,log_pow] at hh
  norm_num at hh
  linarith

end AP
end Step672
