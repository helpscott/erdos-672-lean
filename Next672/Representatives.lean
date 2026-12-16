import Next672.Patterns

/-! Computable representatives and congruence obstructions. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Next672
open Finset

lemma scaled_by_partial {a b q : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : ∀ p : ℕ, p.Prime → b.factorization p = a.factorization p % q) :
    ∃ y : ℕ, a = b * y^q := by
  have le (p : ℕ) : b.factorization p ≤ a.factorization p := by
    by_cases pr : p.Prime
    · rw [h p pr];exact Nat.mod_le _ _
    · rw [(Nat.factorization_eq_zero_iff b p).mpr (.inl pr)];omega
  have dv := (Nat.factorization_le_iff_dvd hb.ne' ha.ne').mp le
  have hz := Nat.div_pos (Nat.le_of_dvd ha dv) hb
  have z (p : ℕ) (pr : p.Prime) : ((a/b).factorization p : ZMod q) = 0 := by
    rw [Nat.factorization_div dv,Finsupp.tsub_apply,Nat.cast_sub (le p),h p pr]
    exact sub_eq_zero.mpr ((ZMod.natCast_eq_natCast_iff' _ _ _).mpr (Nat.mod_mod _ _).symm)
  obtain ⟨y,hy⟩ := power_by_valuations hz z
  exact ⟨y,by rw [←hy,Nat.mul_div_cancel' dv]⟩

def basisCoef (n q : ℕ) (f : ℕ → ℕ) (i : ℕ) : ℕ :=
  ∏ p ∈ (range (n+1)).filter Nat.Prime, p ^ (column n q p (f p) i).val

lemma basisCoef_pos (n q : ℕ) (f : ℕ → ℕ) (i : ℕ) : 0 < basisCoef n q f i :=
  prod_pos fun _ hp => pow_pos (mem_filter.mp hp).2.pos _

lemma basisCoef_fac (n q : ℕ) (f : ℕ → ℕ) (i : ℕ) (hi : i ≤ n) {p : ℕ} (pr : p.Prime) :
    (basisCoef n q f i).factorization p = (column n q p (f p) i).val := by
  rw [basisCoef,Nat.factorization_prod_apply
    (fun j hj => (pow_pos (mem_filter.mp hj).2.pos _).ne')]
  rw [sum_eq_single p]
  · rw [pr.factorization_pow,Finsupp.single_eq_same]
  · intro b hb e
    rw [(mem_filter.mp hb).2.factorization_pow,Finsupp.single_eq_of_ne e.symm]
  · intro ha
    have hn : n < p := by
      by_contra! e
      exact ha (mem_filter.mpr ⟨mem_range.mpr (by omega),pr⟩)
    simp [column_large hi pr hn]

lemma minuscule {a c x q r m : ℕ} (hp : r.Prime) (e : q*m=r-1)
    (hc : a=c*x^q) : a%r = 0 ∨ a^m%r = c^m%r := by
  let _ : Fact r.Prime := ⟨hp⟩
  by_cases z : (a:ZMod r) = 0
  · exact .inl (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp z))
  have u : (x:ZMod r) ≠ 0 := by
    intro h
    have hn : q ≠ 0 := by
      intro f;rw [f,zero_mul] at e;have := hp.two_le;omega
    apply z
    rw [hc,Nat.cast_mul,Nat.cast_pow,h,zero_pow hn,mul_zero]
  right
  apply (ZMod.natCast_eq_natCast_iff' _ _ _).mp
  rw [hc,mul_pow,←pow_mul,e,Nat.cast_mul,Nat.cast_pow x,ZMod.pow_card_sub_one_eq_one u,mul_one]

namespace AP
variable (P : AP)
theorem representatives {q : ℕ} (hw : P.IsPower q) (_hq : 0 < q)
    {i : ℕ} (hi : i ≤ P.n) :
    ∃ x : ℕ, P.term i = basisCoef P.n q P.peak i * x^q := by
  apply scaled_by_partial (P.term_pos _) (basisCoef_pos ..)
  intro p pr
  rw [basisCoef_fac _ _ _ _ hi pr,←P.column_peak hw p hi,ZMod.val_natCast]

lemma mod_pair {r : ℕ} (pr : r.Prime) : P.a%r ≠ 0 ∨ P.d%r ≠ 0 := by
  by_contra! h
  exact Nat.Prime.not_coprime_iff_dvd.mpr
    ⟨r,pr,Nat.dvd_of_mod_eq_zero h.1,Nat.dvd_of_mod_eq_zero h.2⟩ P.cop

lemma test_residue {q r m : ℕ} (hw : P.IsPower q) (hq : 0 < q) (pr : r.Prime)
    (h : q*m=r-1) {i : ℕ} (hi : i ≤ P.n) :
    (P.a%r+i*(P.d%r))%r=0 ∨
    (P.a%r+i*(P.d%r))^m%r=(basisCoef P.n q P.peak i)^m%r := by
  obtain ⟨x,hx⟩ := P.representatives hw hq hi
  have e : P.a%r+i*(P.d%r) ≡ P.term i [MOD r] :=
    (Nat.mod_modEq _ _).add ((Nat.mod_modEq _ _).mul_left _)
  have e' := e.pow m
  unfold Nat.ModEq at e e'
  rw [e,e']
  exact minuscule pr h hx

end AP
end Next672
#print axioms Next672.AP.representatives
#print axioms Next672.AP.test_residue
