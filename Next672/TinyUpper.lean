import Next672.Tiny
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000
namespace Next672
open Real Finset
namespace AP
variable (P : AP)

def tinyFee (i : ℕ) : ℝ := 348 * P.tax (i+2) + 625*(P.tax i+P.tax (i+1))

lemma tight_shift (j : ℕ) (hj : j ≤ 2) :
    ∑ i ∈ range (P.n-1), P.tax (i+j) ≤ log (P.n.factorial:ℝ) := by
  have ss : range (j+(P.n-1)) ⊆ range (P.n+1) :=
    range_mono (by have := P.hn; omega)
  have b : ∑ i ∈ range (P.n+1), P.tax i ≤ log (P.n.factorial:ℝ) := by
    have v := Nat.le_of_dvd (Nat.factorial_pos _) P.part_prod_dvd
    have r : (∏ i ∈ range (P.n+1), (P.smallPart i:ℝ)) ≤ (P.n.factorial:ℝ) := by exact_mod_cast v
    have u (i : ℕ) (_ : i ∈ range (P.n+1)) : 0 < (P.smallPart i:ℝ) := by exact_mod_cast P.small_pos i
    have l := log_le_log (prod_pos u) r
    rw [log_prod (fun i hi => (u i hi).ne')] at l
    exact l
  have h := (sum_le_sum_of_subset_of_nonneg (f := P.tax) ss (fun i _ _ => P.tax_nn i)).trans b
  rw [sum_range_add] at h
  have h₀ : 0 ≤ ∑ i ∈ range j, P.tax i := sum_nonneg (fun i _ => P.tax_nn i)
  have l := (le_add_of_nonneg_left h₀).trans h
  simpa only [Nat.add_comm j] using l

lemma tinyFee_sum : ∑ i ∈ range (P.n-1), P.tinyFee i ≤ 1598*log (P.n.factorial:ℝ) := by
  have h0 := P.tight_shift 0 (by decide)
  simp only [Nat.add_zero] at h0
  have h1 := P.tight_shift 1 (by decide)
  have h2 := P.tight_shift 2 (by decide)
  unfold tinyFee
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_add_distrib]
  linarith only [h0,h1,h2]

lemma cover_16 {q : ℕ} (hw : P.IsPower q) (hq : 23 ≤ q)
    (hn : P.n ≤ 8) {i : ℕ} (hi : i ≤ P.n) : Cover 16 (P.term i) (P.smallPart i) := by
  intro p
  by_cases hd : p.val ∣ P.term i
  · have hp := P.term_in_total p.property hi hd
    by_cases hj : P.idx p.val = i
    · left; rw [← hj]; exact P.leader_16 hw hq hn hp
    · right; rw [P.small_fac hp,extra, ite_eq_right hj]
  · right; rw [Nat.factorization_eq_zero_of_not_dvd hd]; exact Nat.zero_le _

lemma tiny_step {q : ℕ} (hw : P.IsPower q) (hq : 23 ≤ q) (hn : P.n ≤ 8)
    (i : ℕ) (hi : i+2 ≤ P.n) :
    98*(23*log (floorPrime P.n)) ≤ 98*log P.n + 4774*log 2 + P.tinyFee i := by
  have extra7 {m : ℕ} (hm : m ≤ P.n) : Cover 7 (P.term m) (P.smallPart m) :=
    fun p => (P.cover_16 hw hq hn hm p).imp_left (le_trans (by decide))
  obtain ⟨g,T,U,V,hg,ht,hu,hv,cop,add,tp,up,vp⟩ := P.triple i
  have ct := cut_fifteen (P.cover_16 hw hq hn hi) hg ht (P.term_pos _)
  have cu := cover_scale (extra7 (m:=i+1) (by omega)) hg hu (P.term_pos _) (P.small_pos _)
  have cv := cover_cut (extra7 (m:=i) (by omega)) hg hv (P.term_pos _)
  have h := P.budget_tiny hw hq hn hi hg ht hu hv cop add tp up vp ct (cu.weak le_rfl) (cv.weak le_rfl)
  rw [Nat.cast_mul,Nat.cast_ofNat,log_mul (by norm_num)
    (by have := P.small_pos (i+1); positivity)] at h
  unfold tinyFee tax;linarith only [h]

lemma tiny_check {n : ℕ} (lo : 5 ≤ n) (hi : n ≤ 8) :
    ((n:ℝ)-1)*(98*log n + 4774*log 2) + 1598*log (n.factorial:ℝ) <
       ((n:ℝ)-1)*(98*(23*log (floorPrime n))) := by
  have c : ∀ i : Fin 9, 5 ≤ i.val →
    2^(4774*(i.val-1)) * i.val^(98*(i.val-1)) * i.val.factorial^1598 <
      (floorPrime i.val)^(98*23*(i.val-1)) := by decide +kernel
  have h : 2^(4774*(n-1)) * n^(98*(n-1)) * n.factorial^1598 <
      (floorPrime n)^(98*23*(n-1)) := c ⟨n,by omega⟩ lo
  have fp := Nat.factorial_pos n
  have a : (2:ℝ)^(4774*(n-1)) * (n:ℝ)^(98*(n-1)) * (n.factorial:ℝ)^1598 <
      (floorPrime n:ℝ)^(98*23*(n-1)) := by exact_mod_cast h
  have hn : 0 < n := by omega
  have t := Real.log_lt_log (by positivity) a
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_pow,log_pow,log_pow] at t
  push_cast [Nat.cast_sub (show 1 ≤ n by omega)] at t
  linarith only [t]

theorem tiny_upper {q : ℕ} (hq : 23 ≤ q) (lo : 5 ≤ P.n) (hn : P.n ≤ 8) :
    ¬P.IsPower q := by
  intro hw
  have t := tiny_check lo hn
  have s : ∑ _i ∈ range (P.n-1), 98*(23*log (floorPrime P.n)) ≤
      ∑ i ∈ range (P.n-1), (98*log P.n + 4774*log 2 + P.tinyFee i) := by
    apply sum_le_sum
    intro i hi
    exact P.tiny_step hw hq hn _ (by rw [mem_range] at hi;omega)
  rw [sum_const,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,nsmul_eq_mul,
    Nat.cast_sub P.n_pos,Nat.cast_one] at s
  linarith only [t,s,P.tinyFee_sum]

end AP
end Next672
#print axioms Next672.AP.tiny_upper
