import Next672.Short
import Next672.Rational

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace Next672
open Real Finset
namespace AP
variable (P : AP)

lemma term_in_total {p i : ℕ} (hp : p.Prime) (hi : i ≤ P.n)
    (h : p ∣ P.term i) : p ∈ P.base :=
  P.mem_base.mpr ⟨hp, h.trans (dvd_prod_of_mem P.term (mem_range.mpr (by omega)))⟩

lemma vf_bound (hn : P.n ≤ 33) (p : ℕ) (hp : p.Prime) :
    P.n.factorial.factorization p ≤ 31 := by
  have h : P.n < p^6 :=
    (show P.n < 2^6 by omega).trans_le (Nat.pow_le_pow_left hp.two_le _)
  rw [Nat.factorization_factorial hp (Nat.log_lt_of_lt_pow P.n_pos.ne' h)]
  calc
    _ ≤ ∑ j ∈ Ico 1 6, 33 / 2^j := by
      apply sum_le_sum
      intro j _
      exact (Nat.div_le_div_right hn).trans (Nat.div_le_div_left
        (Nat.pow_le_pow_left hp.two_le _) (by positivity))
    _ ≤ 31 := by decide

lemma max_high {q p : ℕ} (hw : P.IsPower q) (hq : 53 ≤ q) (hn : P.n ≤ 33)
    (hp : p ∈ P.base) : 22 ≤ P.e p := by
  have h₁ := P.delete_bound hp
  have h₂ := P.vf_lower hw hp
  have h₃ := P.vf_bound hn p (P.prime _ hp)
  omega

def extra (i p : ℕ) : ℕ := if P.idx p = i then 0 else (P.term i).factorization p

def smallPart (i : ℕ) : ℕ := ∏ p ∈ P.base, p ^ P.extra i p

lemma small_pos (i : ℕ) : 0 < P.smallPart i :=
  prod_pos fun _ hp => pow_pos (P.prime _ hp).pos _

lemma small_fac {p : ℕ} (hp : p ∈ P.base) (i : ℕ) :
    (P.smallPart i).factorization p = P.extra i p := by
  rw [smallPart, Nat.factorization_prod_apply
     (fun a ha => (pow_pos (P.prime _ ha).pos (P.extra i a)).ne')]
  rw [sum_eq_single_of_mem p hp, (P.prime _ hp).factorization_pow, Finsupp.single_eq_same]
  intro b hb hn
  rw [(P.prime _ hb).factorization_pow, Finsupp.single_eq_of_ne hn.symm]

lemma cover_seven {q : ℕ} (hw : P.IsPower q) (hq : 53 ≤ q)
    (hn : P.n ≤ 33) {i : ℕ} (hi : i ≤ P.n) : Cover 7 (P.term i) (P.smallPart i) := by
  intro p
  by_cases hd : p.val ∣ P.term i
  · have hp := P.term_in_total p.property hi hd
    by_cases hj : P.idx p.val = i
    · left; rw [← hj]; exact le_trans (by decide : 7 ≤ 22) (P.max_high hw hq hn hp)
    · right; rw [P.small_fac hp,extra, ite_eq_right hj]
  · right; rw [Nat.factorization_eq_zero_of_not_dvd hd]; exact Nat.zero_le _

lemma extra_sum {p : ℕ} (hp : p ∈ P.base) :
    ∑ i ∈ range (P.n+1), P.extra i p ≤ P.n.factorial.factorization p := by
  have join : P.total.factorization p = P.e p + ∑ i ∈ range (P.n+1), P.extra i p := by
    have hi : P.idx p ∈ range (P.n+1) := mem_range.mpr (Nat.lt_succ_of_le (P.idx_le p))
    rw [P.vf_total]
    conv_rhs =>
      lhs
      rw [show P.e p = ∑ i ∈ range (P.n+1),
        (if P.idx p = i then (P.term i).factorization p else 0) by simp [hi,e]]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    unfold extra
    split <;> simp
  have h := P.delete_bound hp
  omega

lemma part_prod_dvd : (∏ i ∈ range (P.n+1), P.smallPart i) ∣ P.n.factorial := by
  have hz : ∀ i ∈ range (P.n+1), P.smallPart i ≠ 0 := fun i _ => (P.small_pos i).ne'
  rw [← Nat.factorization_le_iff_dvd (prod_ne_zero_iff.mpr hz) (Nat.factorial_ne_zero P.n)]
  intro p
  rw [Nat.factorization_prod_apply hz]
  by_cases hp : p ∈ P.base
  · simpa only [P.small_fac hp] using P.extra_sum hp
  · have hzero (i : ℕ) : (P.smallPart i).factorization p = 0 := by
      rw [smallPart, Nat.factorization_prod_apply
        (fun a ha => (pow_pos (P.prime _ ha).pos (P.extra i a)).ne')]
      apply sum_eq_zero
      intro b hb
      rw [(P.prime _ hb).factorization_pow, Finsupp.single_eq_of_ne (show p ≠ b from fun h => hp (h.symm ▸ hb))]
    simp only [hzero,sum_const_zero,Nat.zero_le]

lemma fact_tight (n : ℕ) (hn : 1 ≤ n) : n.factorial ≤ n^(n-1) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
  induction m with
  | zero => decide
  | succ m ih =>
    rw [← Nat.add_assoc,Nat.factorial_succ,show 1+m+1-1 = (1+m-1)+1 by omega,pow_succ',Nat.mul_le_mul_left_iff (by omega)]
    exact (ih (by omega)).trans (Nat.pow_le_pow_left (by omega) _)

def tax (i : ℕ) : ℝ := log (P.smallPart i)
lemma tax_nn (i : ℕ) : 0 ≤ P.tax i := log_natCast_nonneg _

lemma tax_total : ∑ i ∈ range (P.n+1), P.tax i ≤ ((P.n:ℝ)-1) * log P.n := by
  have h₁ := (Nat.le_of_dvd (Nat.factorial_pos P.n) P.part_prod_dvd).trans (fact_tight P.n P.n_pos)
  have h₂ : ∏ i ∈ range (P.n+1), (P.smallPart i : ℝ) ≤ (P.n:ℝ)^(P.n-1) := by exact_mod_cast h₁
  have pos (i : ℕ) (_ : i ∈ range (P.n+1)) : 0 < (P.smallPart i : ℝ) := by exact_mod_cast P.small_pos i
  have hh := log_le_log (prod_pos pos) h₂
  rw [log_prod (fun i hi => (pos i hi).ne'), log_pow,Nat.cast_sub P.n_pos, Nat.cast_one] at hh
  exact hh

end AP
end Next672
