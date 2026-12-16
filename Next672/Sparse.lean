module
public import OAI.NumberTheory.Beal.Cyclic.FiberNumbers
public import OAI.NumberTheory.Beal.Cyclic.Bridge
public import OAI.NumberTheory.Beal.Cyclic.LocalEstimate
import all OAI.NumberTheory.Beal.Cyclic.FiberGlobal
import all OAI.NumberTheory.Beal.Cyclic.FiberLocal
import OAI.NumberTheory.Beal.Numerics
/-!
A modification of Cyclic/FiberGlobal.lean by OpenAI (Apache 2.0, version
d8a83e95f2784780115951f4e26343f0de305676). Here the small valuations of X−Y
may be discarded. The local inactive estimate is used at those primes.
The analytic inequality, the two local estimates and all constants of the
original bound are unmodified.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace OAI.NumberTheory.Beal.Cyclic.Fiber
open Real Shape
variable {F : Fiber} {M j : ℝ}

theorem valid_six_672 : six.Valid 6 0.45 := by
  constructor <;> simp [unitGain, q, minM, s, score, weightLog, same, cap] <;> beal_num

theorem valid_four_672 : four.Valid 5 0.5675 := by
  constructor <;> simp [unitGain, q, minM, s, score, weightLog, same, cap] <;> beal_num

section
variable {p : Nat.Primes} {X Y r : PadicAlgCl p.val} {g : ℝ}

inductive SparseInput (F : Fiber) (M j : ℝ) (X Y : PadicAlgCl p.val) (g : ℝ) : Prop where
  | active (inp : F.Input M j X Y g)
  | idle {x y tax : ℝ} (hx : F.Pays X x tax) (hy : F.Pays Y y tax)
      (cop : min x y = 0) (nn : 0 ≤ tax) (le : g ≤ -tax)

lemma SparseInput.padMin (inp : F.SparseInput M j X Y g)
    {a b : PadicAlgCl p.val} (ha : a ^ F.k = X) (hb : b ^ F.k = Y) :
    F.s.padMin a b = 0 := by
  cases inp with
  | active i => exact i.padMin ha hb
  | idle hx hy cop _ _ =>
    subst X Y
    have vx := hx.one.val.of_pow F.k_pos.ne'
    have vy := hy.one.val.of_pow F.k_pos.ne'
    rw [Shape.padMin, vx.padVal, vy.padVal, min_div_div_right (Nat.cast_nonneg _)]
    rw [cop, zero_div, mul_zero]

lemma SparseInput.gain (h : F.Valid M j) (inp : F.SparseInput M j X Y g)
    (hr : r ^ F.k = X / Y) :
    ∃ a b, F.s.Local p F.q r a ∧ F.s.Local p F.q (F.mate r) b ∧
      2 * (g - F.loss p.val) ≤ a + b := by
  cases inp with
  | active i => exact i.gain h hr
  | idle hx hy cop nn le =>
    refine ⟨_, _, inactive hx hy cop nn hr,
      inactive hx hy cop nn ((F.mate_pow r).trans hr), ?_⟩
    linarith only [le]
end

variable {ι : Type} {X Y : ι → Qbar}

private lemma localPair672 (h : F.Valid M j) (p : Nat.Primes)
    (σ : Qbar →+* PadicAlgCl p.val) {X Y : Qbar} (rt : Roots F X Y) {g : ℝ}
    (inp : F.SparseInput M j (σ X) (σ Y) g) :
    ∃ f : Bool → ℝ,
      (∀ i, F.s.Local p F.q (σ (rt.a i) / σ (rt.b i)) (f i) ∧
        F.s.padMin (σ (rt.a i)) (σ (rt.b i)) = 0) ∧
      2 * (g - F.loss p.val) ≤ ∑ i, f i := by
  have xa i : (σ (rt.a i))^F.k = σ X := by rw [← map_pow, rt.ha]
  have xb i : (σ (rt.b i))^F.k = σ Y := by rw [← map_pow, rt.hb]
  obtain ⟨a,b,ha,hb,ge⟩ :=
    inp.gain h (show (σ (rt.a true) / σ (rt.b true))^F.k = σ X / σ Y
      from by rw [div_pow, xa, xb])
  refine ⟨fun i => bif i then a else b, fun i => ⟨?_, inp.padMin (xa i) (xb i)⟩, ?_⟩
  · cases i
    · have mapMate (z : Qbar) : σ (F.mate z) = F.mate (σ z) := by
        unfold mate
        split <;> simp
      rw [← map_div₀, rt.mate, mapMate, map_div₀]
      exact hb
    · exact ha
  · rw [Fintype.sum_bool]
    exact ge

/-- Bound a sum of input gains across all primes. -/
theorem sparse_bound [Fintype ι] [Nonempty ι]
    (global : Global Shape.Local) (h : F.Valid M j) (fam : F.Family X Y)
    {A G : ℝ} {g : Nat.Primes → ℝ} (sum : HasPrimeSum g G)
    (big : 9 ≤ A)
    (atInfinity : ∀ (σ : Qbar →+* ℂ) i, F.arch (σ (X i)) (σ (Y i)) ≤ A)
    (atFinite : ∀ (p : Nat.Primes) (σ : Qbar →+* PadicAlgCl p.val),
      ∃ u : ι → ℝ, (∀ i, F.SparseInput M j (σ (X i)) (σ (Y i)) (u i)) ∧
        Fintype.card ι * g p ≤ ∑ i, u i) :
    G ≤ A + F.expense (Fintype.card ι) := by
  let t (i : ι) := (roots F (X i) (Y i)).some
  let a (i : ι × Bool) := (t i.1).a i.2
  let b (i : ι × Bool) := (t i.1).b i.2
  obtain ⟨w,hw⟩ := F.s.exists_root Qbar
  obtain ⟨R,mem,card,avoid,stable⟩ := envelope fam w
  have ab (i : ι × Bool) : a i / b i ∈ R := by
    apply mem i.1
    unfold a b
    rw [div_pow, Roots.ha, Roots.hb]
  have net := sum.sub F.sum_loss
  rw [expense, ← add_assoc, ← add_assoc, ← sub_le_iff_le_add, ← net.eq]
  refine (global F.s w R a b F.q A _ _ hw stable avoid ab F.one_lt_q
    net.fin HasPrimeSum.zero.fin ?_ ?_ (by rwa [HasPrimeSum.zero.eq, add_zero])).trans ?_
  · intro i σ
    unfold a b
    rw [arch_pow, arch_pow, ← map_pow, ← map_pow, Roots.ha, Roots.hb]
    exact atInfinity σ i.1
  · intro p σ
    obtain ⟨u,inp,ge⟩ := atFinite p σ
    choose f loc total using fun i => localPair672 h p σ (t i) (inp i)
    refine ⟨fun i => f i.1 i.2,
      fun i => ⟨(loc _ _).1, (loc _ _).2.le⟩, ?_⟩
    have e (i : ι × Bool) : F.s.padMin (σ (a i)) (σ (b i)) = 0 := (loc _ _).2
    simp only [e, add_zero, Fintype.card_prod, Fintype.card_bool]
    rw [Fintype.sum_prod_type]
    refine le_trans ?_ (Finset.sum_le_sum (fun i _ => total i))
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    push_cast
    linarith only [ge]
  · have n_pos := F.s.n_pos
    have c_pos : 0 < R.card := Finset.card_pos.mpr ⟨_,ab (Classical.ofNonempty)⟩
    gcongr
    rw [d, div_le_iff₀ (by norm_num : (0:ℝ)<2)]
    have le : (R.card : ℝ) ≤ 2 * (Fintype.card ι * F.k : ℝ) := by exact_mod_cast card
    linarith only [mul_le_mul_of_nonneg_left le (Nat.cast_nonneg F.s.n)]

end OAI.NumberTheory.Beal.Cyclic.Fiber

#print axioms OAI.NumberTheory.Beal.Cyclic.Fiber.sparse_bound
