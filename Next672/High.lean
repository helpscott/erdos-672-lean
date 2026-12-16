import Next672.Height
import Next672.Triple
import OAI.NumberTheory.Beal.SpectralBound.Inequality
import Next672.Rational

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace Next672
open Real Finset
namespace AP
variable (P : AP)


lemma shift_sum (j : ℕ) (hj : j ≤ 2) :
    ∑ i ∈ range (P.n-1), P.tax (i+j) ≤ ((P.n:ℝ)-1)*log P.n := by
  have ss : range (j+(P.n-1)) ⊆ range (P.n+1) :=
    range_mono (by have := P.hn; omega)
  have h := (sum_le_sum_of_subset_of_nonneg (f := P.tax) ss (fun i _ _ => P.tax_nn i)).trans P.tax_total
  rw [sum_range_add] at h
  have h₀ : 0 ≤ ∑ i ∈ range j, P.tax i := sum_nonneg (fun i _ => P.tax_nn i)
  have l := (le_add_of_nonneg_left h₀).trans h
  simpa only [Nat.add_comm j] using l

def error3 (i : ℕ) : ℝ := 0.45 * P.tax (i+2) + (5/6)*(P.tax i + P.tax (i+1))

lemma choose_three : ∃ i : ℕ, i+2 ≤ P.n ∧ P.error3 i ≤ (0.45 + 5/3)*log P.n := by
  have h0 := P.shift_sum 0 (by decide)
  simp only [Nat.add_zero] at h0
  have h1 := P.shift_sum 1 (by decide)
  have h2 := P.shift_sum 2 (by decide)
  have ss : ∑ i ∈ range (P.n-1), P.error3 i ≤
      ((P.n:ℝ)-1)*((0.45+5/3)*log P.n) := by
    unfold error3
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_add_distrib]
    linarith only [h0,h1,h2]
  have n := P.hn
  by_contra! e
  have h := sum_lt_sum_of_nonempty
    (s := range (P.n-1)) (f := fun _ => (0.45+5/3)*log P.n) (g := P.error3)
    (nonempty_range_iff.mpr (by omega)) (fun i hi => e i (by rw [mem_range] at hi; omega))
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_sub P.n_pos,Nat.cast_one] at h
  exact h.not_ge ss


open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Cyclic.Fiber

lemma arch_height {U V : ℕ} (hu : 0 < U) (hv : 0 < V)
    (u : U ≤ 2*P.top) (v : V ≤ 2*P.top) :
    log ((U:ℝ)^(2/six.d) + (V:ℝ)^(2/six.d)) ≤ P.ht/3 + 1 := by
  have tp : 0 < (P.top:ℝ) := by exact_mod_cast P.top_pos
  have u' : (U:ℝ) ≤ 2*P.top := by exact_mod_cast u
  have v' : (V:ℝ) ≤ 2*P.top := by exact_mod_cast v
  have x := rpow_le_rpow (by positivity) u' (show 0 ≤ 2/six.d by rw [d_six]; norm_num)
  have y := rpow_le_rpow (by positivity) v' (show 0 ≤ 2/six.d by rw [d_six]; norm_num)
  apply (log_le_log (by positivity) (add_le_add x y)).trans
  rw [← two_mul,log_mul (by positivity) (by positivity),log_rpow (by positivity),
    log_mul (by positivity) (by positivity),d_six]
  unfold ht
  linarith only [log_two_lt_d9]

lemma cyc_step {q : ℕ} (hw : P.IsPower q) (hq : 53 ≤ q)
    (hn : P.n ≤ 33) (i : ℕ) (hi : i+2 ≤ P.n) :
    0.45 * (P.ht - log P.n - log 2) - P.error3 i - (5/6)*log 2 ≤ P.ht/3 + 1 + 3.002 := by
  obtain ⟨g,T,U,V,hg,ht,hu,hv,cop,add,tp,up,vp⟩ := P.triple i
  obtain ⟨lt,lu,lv⟩ := P.triple_bounds hi hg ht hu hv tp
  have lb := P.strong_height hw hq hn
  have ct := cover_cut (P.cover_seven hw hq hn hi) hg ht (P.term_pos _)
  have cu := cover_scale (P.cover_seven hw hq hn (i:=i+1) (by omega)) hg hu
    (P.term_pos _) (P.small_pos _)
  have cv := cover_cut (P.cover_seven hw hq hn (i:=i) (by omega)) hg hv (P.term_pos _)
  have glob := global_of_spectral (@Spectral.inequality) localBridge
  have eq : (U:ℤ) - V = T := by omega
  have h := rational_bound (f:=6) (r:=5/6) glob valid_six_672 (by rw [d_six]; norm_num)
    (by decide) (by norm_num) (by rw [d_six]; norm_num) (by norm_num) tp up vp cop ct cu cv
    (X:=(U:ℤ)) (Y:=(V:ℤ)) (by simp) (by simp) eq (by linarith only [lb.2])
    (P.arch_height up vp lu lv)
  rw [Nat.cast_mul,Nat.cast_ofNat,log_mul (by norm_num)
    (by have := P.small_pos (i+1); positivity)] at h
  unfold error3 tax
  linarith only [h,expense_six, lt]

theorem high_impossible {q : ℕ} (hq : 53 ≤ q) (hn : P.n ≤ 33) :
    ¬P.IsPower q := by
  intro hw
  obtain ⟨i,hi,he⟩ := P.choose_three
  have h := P.cyc_step hw hq hn i hi
  obtain ⟨lo,hi⟩ := P.strong_height hw hq hn
  linarith only [log_two_lt_d9,he,h,lo,hi]

end AP

theorem high_power {a d k q : ℕ} (ha : 0 < a) (hd : 0 < d) (cop : a.Coprime d)
    (hk : 4 ≤ k) (hk' : k ≤ 34) (hq : 53 ≤ q) (y : ℕ) :
    (∏ i ∈ range k, (a+i*d)) ≠ y^q := by
  let P : AP := ⟨a,d,k-1,ha,hd,by omega,cop⟩
  intro e
  apply P.high_impossible hq (by dsimp [P]; omega)
  exact ⟨y,by simpa [AP.total,AP.term,P,Nat.sub_add_cancel (show 1 ≤ k by omega)] using e⟩

end Next672
#print axioms Next672.high_power
