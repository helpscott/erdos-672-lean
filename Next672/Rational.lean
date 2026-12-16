module
public import Next672.Sparse

/-!
Rational form with explicit integer losses. Parts of the proof of the
one-element family bound are adapted from OpenAI, Cyclic/Rational.lean,
Apache 2.0, revision d8a83e95f2784780115951f4e26343f0de305676.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Next672
open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Beal.Cyclic.Fiber

/-- Every valuation smaller than m can be charged to the indicated integer B. -/
def Cover (m : ℕ) (A B : ℕ) : Prop :=
  ∀ p : Nat.Primes, m ≤ A.factorization p.val ∨ A.factorization p.val ≤ B.factorization p.val

def val (p : Nat.Primes) (U : ℕ) : ℝ := U.factorization p.val

lemma vnn (p : Nat.Primes) (U : ℕ) : 0 ≤ val p U := Nat.cast_nonneg _

variable {F : Fiber} {T U V B C D m f : ℕ} {r j : ℝ}

lemma cop_min (p : Nat.Primes) (hu : 0 < U) (hv : 0 < V) (hc : U.Coprime V) :
    min (val p U) (val p V) = 0 := by
  unfold val
  rw [← Nat.cast_min]
  change ((((U.factorization ⊓ V.factorization) : ℕ →₀ ℕ) p.val : ℕ) : ℝ) = 0
  rw [← Nat.factorization_gcd hu.ne' hv.ne', hc.gcd_eq_one]
  simp

lemma cover_pay (p : Nat.Primes) (pos : 0 < U) {X : ℤ} (absEq : X.natAbs = U)
    (full : Cover f U C) (fd : F.d = f) (nn : 0 ≤ r) (rate : 1 ≤ r + 1 / F.d) :
    F.Pays (X : PadicAlgCl p.val) (val p U) (r * val p C) := by
  have ne : X ≠ 0 := by omega
  have one : JExact (X : PadicAlgCl p.val) (val p U) (val p U - 1) := by
    rw [val, Nat.factorization_def U p.property, ← absEq]
    exact .intCast ne
  refine ⟨vnn p U, one, ?_⟩
  have hfd := F.d_pos
  have tax := mul_nonneg nn (vnn p C)
  by_cases hz : U.factorization p.val = 0
  · have he : val p U = 0 := by simp [val,hz]
    apply ((JBound.intCast X).exact one.val).mono
    rw [he,zero_div]
    linarith only [tax]
  apply one.mono
  apply sub_le_sub_left
  rcases full p with h | h
  · have le : F.d ≤ val p U := by rw [fd]; exact Nat.cast_le.mpr h
    linarith only [tax,(one_le_div hfd).mpr le]
  · have hp : 1 ≤ val p U := by unfold val; exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz
    have hc : val p U ≤ val p C := Nat.cast_le.mpr h
    calc
      _ ≤ val p U := hp
      _ = 1 * val p U := (one_mul _).symm
      _ ≤ (r + 1 / F.d) * val p U := mul_le_mul_of_nonneg_right rate (vnn ..)
      _ = r * val p U + val p U / F.d := by ring
      _ ≤ _ := by gcongr

theorem rational_bound (global : Global Shape.Local) (good : F.Valid m j)
    (fd : F.d = f) (nf : F ≠ .three)
    (nn : 0 ≤ r) (rate : 1 ≤ r + 1 / F.d) (jn : 0 ≤ j)
    (ht : 0 < T) (hu : 0 < U) (hv : 0 < V) (cop : U.Coprime V)
    (ff : Cover m T B) (fu : Cover f U C) (fv : Cover f V D)
    {X Y : ℤ} (absX : X.natAbs = U) (absY : Y.natAbs = V)
    (diff : X - Y = T)
    {A : ℝ} (big : 9 ≤ A)
    (top : log ((U : ℝ) ^ (2 / F.d) + (V : ℝ) ^ (2 / F.d)) ≤ A) :
    j * (log T - log B) - r * (log C + log D) ≤ A + F.expense 1 := by
  have fam : F.Family (fun _ : Unit => (X : Qbar)) (fun _ => (Y : Qbar)) := by
    have x : (X : Qbar) ≠ 0 := by exact_mod_cast show X ≠ 0 from by omega
    have y : (Y : Qbar) ≠ 0 := by exact_mod_cast show Y ≠ 0 from by omega
    have xy : (X : Qbar) ≠ Y := by exact_mod_cast show X ≠ Y from by omega
    exact ⟨fun _ => x, fun _ => y, fun _ => xy, fun eq => (nf eq).elim, by simp⟩
  rw [← Fintype.card_unit]
  refine sparse_bound global good fam
    ((((HasPrimeSum.factorization T).sub (HasPrimeSum.factorization B)).const_mul j).sub
      (((HasPrimeSum.factorization C).add (HasPrimeSum.factorization D)).const_mul r)) big ?_ ?_
  · intro σ i
    have norm (z : ℤ) : ‖σ z‖ = z.natAbs := by simp
    rw [arch, norm, norm, absX, absY]
    exact top
  · intro p σ
    rw [map_intCast, map_intCast]
    let τ := r * (val p C + val p D)
    have tax : 0 ≤ τ := mul_nonneg nn (add_nonneg (vnn ..) (vnn ..))
    have px : F.Pays (X : PadicAlgCl p.val) (val p U) τ :=
      (cover_pay p hu absX fu fd nn rate).mono
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (vnn ..)) nn)
    have py : F.Pays (Y : PadicAlgCl p.val) (val p V) τ :=
      (cover_pay p hv absY fv fd nn rate).mono
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (vnn ..)) nn)
    have inp : F.SparseInput m j (X : PadicAlgCl p.val) Y
        (j * (val p T - val p B) - τ) := by
      rcases ff p with e|e
      · refine .active (.mk px py (cop_min p hu hv cop) ?_ (.inr (Nat.cast_le.mpr e)) tax ?_)
        · rw [← Int.cast_sub, diff, Int.cast_natCast, Nat.factorization_def _ p.property]
          exact .natCast ht.ne'
        · gcongr; exact sub_le_self _ (vnn ..)
      · have le : val p T ≤ val p B := Nat.cast_le.mpr e
        refine .idle px py (cop_min p hu hv cop) tax ?_
        linarith only [mul_nonpos_of_nonneg_of_nonpos jn (sub_nonpos.mpr le)]
    exact ⟨fun _ => _, fun _ => inp, by simp [val, τ]⟩

end Next672
#print axioms Next672.rational_bound
