import Next672.Columns
import Next672.Endpoints
/-! Translation of the finite valuation patterns into Diophantine statements. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace Next672
open Finset

theorem power_by_valuations {a q : ℕ} (ha : 0 < a)
    (h : ∀ p : ℕ, p.Prime → (a.factorization p : ZMod q) = 0) :
    ∃ y : ℕ, a = y^q := by
  refine ⟨∏ p ∈ a.primeFactors, p^(a.factorization p/q), ?_⟩
  rw [←prod_pow]
  refine (Nat.prod_primeFactors_pow_factorization ha.ne').trans ?_
  apply prod_congr rfl
  intro p hp
  have dv := (ZMod.natCast_eq_zero_iff _ _).mp (h p (Nat.mem_primeFactors.mp hp).1)
  rw [←pow_mul,Nat.div_mul_cancel dv]

lemma scaled_power {a b q : ℕ} (ha : 0 < a) (hb : 0 < b) (small : b < 2^q)
    (h : ∀ p : ℕ, p.Prime → (a.factorization p : ZMod q) = (b.factorization p : ZMod q)) :
    ∃ y : ℕ, a = b * y^q := by
  have le (p : ℕ) : b.factorization p ≤ a.factorization p := by
    by_cases pr : p.Prime
    · have e : b.factorization p < q := by
        have k : p ^ b.factorization p ≤ b := Nat.le_of_dvd hb (Nat.ordProj_dvd _ _)
        exact (Nat.pow_lt_pow_iff_right pr.one_lt).mp
          (k.trans_lt (small.trans_le (Nat.pow_le_pow_left pr.two_le _)))
      have m := (ZMod.natCast_eq_natCast_iff' _ _ _).mp (h p pr)
      rw [Nat.mod_eq_of_lt e] at m
      exact m ▸ Nat.mod_le _ _
    · rw [(Nat.factorization_eq_zero_iff b p).mpr (.inl pr)];omega
  have dv := (Nat.factorization_le_iff_dvd hb.ne' ha.ne').mp le
  have hp := Nat.div_pos (Nat.le_of_dvd ha dv) hb
  have z (p : ℕ) (pr : p.Prime) : ((a/b).factorization p : ZMod q) = 0 := by
    rw [Nat.factorization_div dv,Finsupp.tsub_apply,Nat.cast_sub (le p),h p pr,sub_self]
  obtain ⟨y,hy⟩ := power_by_valuations hp z
  exact ⟨y,by rw [←hy,Nat.mul_div_cancel' dv]⟩

lemma fac_small {n t p : ℕ} (ht : t ≤ n) (pr : p.Prime) (hn : n < p) :
    (indexFac n t).factorization p = 0 := by
  apply Nat.factorization_eq_zero_of_not_dvd
  intro h
  exact hn.not_ge (pr.dvd_factorial.mp (h.trans (Nat.factorial_mul_factorial_dvd_factorial ht)))

lemma column_large {n t q p i : ℕ} (hi : i ≤ n) (pr : p.Prime) (hn : n < p) :
    column n q p t i = 0 := by
  rw [column]
  split
  · rfl
  · split
    · simp [fac_small (n:=n) (t:=t) (by omega) pr hn]
    · have v : gap i t < p := by unfold gap;omega
      simp [Nat.factorization_eq_zero_of_lt v]

namespace AP
variable (P : AP)

def Pattern (q t : ℕ) :=
  ∀ p : ℕ, p.Prime → p ≤ P.n → ∀ i ≤ P.n,
    column P.n q p (P.peak p) i = column P.n q p t i

lemma pattern_all {q t : ℕ} (hw : P.IsPower q) (hp : P.Pattern q t) {i : ℕ}
    (hi : i ≤ P.n) (p : ℕ) (pr : p.Prime) :
    ((P.term i).factorization p : ZMod q) = column P.n q p t i := by
  rcases le_or_gt p P.n with le|lt
  · exact (P.column_peak hw p hi).trans (hp p pr le i hi)
  · rw [P.large_zero hw hi lt, column_large hi pr lt]

theorem all_pure {q t : ℕ} (hw : P.IsPower q) (hp : P.Pattern q t) (ht : P.n < t)
    {i : ℕ} (hi : i ≤ P.n) : ∃ y : ℕ, P.term i = y^q := by
  apply power_by_valuations (P.term_pos i)
  intro p pr
  rw [P.pattern_all hw hp hi p pr,column,ite_eq_left ht]

theorem central {q t : ℕ} (hw : P.IsPower q) (hp : P.Pattern q t) (ht : t ≤ P.n) :
    ∃ y : ℕ, indexFac P.n t * P.term t = y^q := by
  have hf : 0 < indexFac P.n t := Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  apply power_by_valuations (Nat.mul_pos hf (P.term_pos _))
  intro p pr
  rw [Nat.factorization_mul hf.ne' (P.term_pos _).ne',Finsupp.add_apply,Nat.cast_add,
      P.pattern_all hw hp ht p pr,column,ite_eq_right (not_lt.mpr ht),ite_eq_left rfl,add_neg_cancel]

theorem off_centre {q t i : ℕ} (hw : P.IsPower q) (hp : P.Pattern q t)
    (ht : t ≤ P.n) (hi : i ≤ P.n) (ne : i ≠ t) (v : gap i t < 2^q) :
    ∃ y : ℕ, P.term i = gap i t * y^q := by
  apply scaled_power (P.term_pos _) (by unfold gap;omega) v
  intro p pr
  rw [P.pattern_all hw hp hi p pr,column,ite_eq_right (not_lt.mpr ht),ite_eq_right ne]

theorem off_square {t i : ℕ} (hw : P.IsPower 2) (hp : P.Pattern 2 t)
    (ht : t ≤ P.n) (hi : i ≤ P.n) (ne : i ≠ t) :
    IsSquare (gap i t * P.term i) := by
  have pos : 0 < gap i t := by unfold gap;omega
  apply (isSquare_iff_exists_sq _).mpr
  apply power_by_valuations (Nat.mul_pos pos (P.term_pos _))
  intro p pr
  rw [Nat.factorization_mul pos.ne' (P.term_pos _).ne',Finsupp.add_apply,Nat.cast_add,
    P.pattern_all hw hp hi p pr,column,ite_eq_right (not_lt.mpr ht),ite_eq_right ne]
  exact add_eq_zero_iff_neg_eq.mpr (ZMod.neg_eq_self_mod_two _)

theorem square_zero (hw : P.IsPower 2) {t : ℕ} (hp : P.Pattern 2 t) (ht : P.n < t) : False := by
  apply zero_pattern P.ha P.hd
  intro i hi
  exact (isSquare_iff_exists_sq _).mpr (P.all_pure hw hp ht (by have := P.hn;omega))

theorem square_endpoints (hw : P.IsPower 2) (hn : 12 ≤ P.n)
    (hp : P.Pattern 2 0 ∨ P.Pattern 2 P.n ∨ P.Pattern 2 (P.n+1)) : False := by
  rcases hp with h|h|h
  · apply left_pattern (d:=P.d) P.ha
    intro i a b
    have e := P.off_square hw h (Nat.zero_le _) (show i ≤ P.n by omega) (by omega)
    rwa [show gap i 0=i by unfold gap;omega] at e
  · apply right_pattern (d:=P.d) P.ha hn
    intro i a b
    have e := P.off_square hw h le_rfl (show P.n-i ≤ P.n by omega) (by omega)
    rwa [show gap (P.n-i) P.n=i by unfold gap;omega] at e
  · exact P.square_zero hw h (by omega)
end AP
end Next672
#print axioms Next672.AP.off_centre
#print axioms Next672.AP.square_endpoints
