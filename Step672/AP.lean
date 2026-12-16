import Step672.Gain
import Mathlib.NumberTheory.Chebyshev

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Step672
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Spectral OAI.NumberTheory.Beal.Weighted
open OAI.NumberTheory.Transcendence.Arith NumberField Real
open scoped Matrix BigOperators

open Finset

structure AP where
  a : ℕ
  d : ℕ
  n : ℕ
  ha : 0 < a
  hd : 0 < d
  hn : 34 ≤ n
  cop : a.Coprime d

namespace AP
variable (P : AP)
def term (i : ℕ) : ℕ := P.a + i*P.d
def total : ℕ := ∏ i ∈ range (P.n + 1), P.term i
def base : Finset ℕ := P.total.primeFactors
def top : ℕ := P.term P.n
def ht : ℝ := log P.top

lemma n_pos : 0 < P.n := lt_of_lt_of_le (by norm_num) P.hn
lemma term_pos (i : ℕ) : 0 < P.term i := by unfold term; have := P.ha; positivity
lemma total_pos : 0 < P.total := prod_pos fun i _ => P.term_pos i
lemma top_pos : 0 < P.top := P.term_pos _
lemma cast_top : (P.top : ℝ) = (P.a:ℝ) + P.n*P.d := by simp [top, term]
lemma ht_pos : 0 < P.ht := by
  apply Real.log_pos
  exact_mod_cast (show 1 < P.top by unfold top term; nlinarith [P.hn,P.hd,P.ha])

lemma term_le {i : ℕ} (hi : i ≤ P.n) : P.term i ≤ P.top :=
  Nat.add_le_add_left (Nat.mul_le_mul_right _ hi) _

lemma mem_base {p : ℕ} : p ∈ P.base ↔ p.Prime ∧ p ∣ P.total := by
  simp [base,Nat.mem_primeFactors,P.total_pos.ne']

lemma prime (p : ℕ) (hp : p ∈ P.base) : p.Prime := (P.mem_base.mp hp).1

lemma term_cop (i : ℕ) : (P.term i).Coprime P.d := by
  exact (Nat.coprime_add_mul_right_left _ _ _).mpr P.cop

theorem pick (p : ℕ) :
    ∃ i ≤ P.n, ∀ j ≤ P.n, (P.term j).factorization p ≤ (P.term i).factorization p := by
  obtain ⟨i,hi,h⟩ := exists_max_image (range (P.n+1)) (fun i => (P.term i).factorization p)
    (nonempty_range_iff.mpr (Nat.succ_ne_zero P.n))
  exact ⟨i,by simpa using hi,fun j hj => h j (by simpa using hj)⟩

def idx (p : ℕ) := (P.pick p).choose
def e (p : ℕ) := (P.term (P.idx p)).factorization p
def wt (p : ℕ) := mass p (P.e p)

lemma wt_nonneg (p : ℕ) : 0 ≤ P.wt p := mass_nonneg _ _
lemma idx_le (p : ℕ) : P.idx p ≤ P.n := (P.pick p).choose_spec.1
lemma max_e (p i : ℕ) (hi : i ≤ P.n) : (P.term i).factorization p ≤ P.e p :=
  (P.pick p).choose_spec.2 i hi
lemma vf_total (p : ℕ) : P.total.factorization p =
    ∑ i ∈ range (P.n+1), (P.term i).factorization p :=
  Nat.factorization_prod_apply (fun i _ => (P.term_pos i).ne')
lemma e_pos {p : ℕ} (hp : p ∈ P.base) : 0 < P.e p := by
  obtain ⟨pr,dv⟩ := P.mem_base.mp hp
  have h := pr.factorization_pos_of_dvd P.total_pos.ne' dv
  rw [P.vf_total] at h
  by_contra! he
  have eq : ∑ i ∈ range (P.n+1), (P.term i).factorization p = 0 :=
    sum_eq_zero fun i hi => Nat.eq_zero_of_le_zero
      ((P.max_e p i (by simpa using hi)).trans he)
  exact h.ne' eq

lemma not_dvd_step {p : ℕ} (hp : p ∈ P.base) : ¬ p ∣ P.d := by
  have h := P.e_pos hp
  have hdiv : p ∣ P.term (P.idx p) := by
    by_contra h'
    exact h.ne' (Nat.factorization_eq_zero_of_not_dvd h')
  intro h'
  exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,P.prime p hp,hdiv,h'⟩ (P.term_cop _)

lemma v_ge_e (p : ℕ) : P.e p ≤ P.total.factorization p := by
  rw [P.vf_total]
  exact single_le_sum (f := fun i => (P.term i).factorization p)
    (fun _ _ => Nat.zero_le _) (show P.idx p ∈ range (P.n+1) by simpa using P.idx_le p)

lemma prime_power_le (p : ℕ) : p ^ P.e p ≤ P.top :=
  (Nat.le_of_dvd (P.term_pos _) (Nat.ordProj_dvd _ p)).trans (P.term_le (P.idx_le p))

end AP
end Step672
