import Step672.Mass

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
def IsPower (q : ℕ) := ∃ y : ℕ, P.total = y ^ q
def BigFactor := ∃ p ∈ P.base, P.n < p

theorem vf_lower {q p : ℕ} (hw : P.IsPower q) (hp : p ∈ P.base) :
    q ≤ P.total.factorization p := by
  obtain ⟨y,hy⟩ := hw
  have hpos := lt_of_lt_of_le (P.e_pos hp) (P.v_ge_e p)
  rw [hy,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] at hpos ⊢
  exact Nat.le_mul_of_pos_right _ (Nat.pos_of_mul_pos_left hpos)

theorem primary_small {q p : ℕ} (hw : P.IsPower q) (hp : p ∈ P.base) (he : P.e p < q) :
    p ≤ P.n := by
  by_contra! h
  exact he.not_ge ((P.vf_lower hw hp).trans_eq (P.large_prime_eq hp h))

theorem single_small {q p : ℕ} (hw : P.IsPower q) (hp : p ∈ P.base)
    (hq : 3 ≤ q) (he : P.e p = 1) : 2*p ≤ P.n := by
  by_contra! h
  have h1 := P.factorial_lt_two (P.prime p hp) h
  have h2 := P.vf_lower hw hp
  have h3 := P.delete_bound hp
  omega

theorem large_factor_pow {q p : ℕ} (hw : P.IsPower q) (hp : p ∈ P.base) (h : P.n < p) :
    p ^ q ≤ P.top := by
  have hq := (P.vf_lower hw hp).trans_eq (P.large_prime_eq hp h)
  exact (Nat.pow_le_pow_right (P.prime p hp).pos hq).trans (P.prime_power_le p)

theorem lower_top {q : ℕ} (hw : P.IsPower q) (hb : P.BigFactor) (hq : 0 < q) :
    P.n^q < P.top := by
  obtain ⟨p,hp,hpn⟩ := hb
  exact lt_of_lt_of_le (Nat.pow_lt_pow_left hpn hq.ne') (P.large_factor_pow hw hp hpn)

theorem all_pow {q p : ℕ} (hw : P.IsPower q) (hb : P.BigFactor) (hq : 0 < q)
    (hp : p ∈ P.base) : p^q ≤ P.top := by
  rcases le_or_gt p P.n with h|h
  · exact (Nat.pow_le_pow_left h q).trans (P.lower_top hw hb hq).le
  · exact P.large_factor_pow hw hp h

theorem ht_gt {q : ℕ} (hw : P.IsPower q) (hb : P.BigFactor) (hq : 0 < q) :
    q * log P.n < P.ht := by
  have hn := P.n_pos
  have h : (P.n:ℝ)^q < P.top := by exact_mod_cast P.lower_top hw hb hq
  have h' := log_lt_log (by positivity) h
  rwa [log_pow] at h'

theorem ht_ge_two {q : ℕ} (hw : P.IsPower q) (hb : P.BigFactor) (hq : 2 ≤ q) :
    2*log P.n ≤ P.ht := by
  apply le_trans _ (P.ht_gt hw hb (by omega)).le
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hq) (log_natCast_nonneg _)

/-- Distinct prime factors of the product give a lower bound on its last term. -/
theorem rank_ht {q z : ℕ} (hw : P.IsPower q) (hb : P.BigFactor) (hq : 0 < q)
    (hz : 0 < z) (hcount : (Nat.primesLE (z-1)).card < P.base.card) :
    q*log z ≤ P.ht := by
  obtain ⟨p,hp,hnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hcount
  have hz' : z ≤ p := by
    rw [Nat.mem_primesLE] at hnot
    by_contra! h
    exact hnot ⟨by omega, P.prime p hp⟩
  have h0 : z^q ≤ P.top := (Nat.pow_le_pow_left hz' q).trans (P.all_pow hw hb hq hp)
  have h := log_le_log (show (0:ℝ) < (z:ℝ)^q by positivity)
    (show (z:ℝ)^q ≤ P.top by exact_mod_cast h0)
  rwa [log_pow] at h

end AP
end Step672
