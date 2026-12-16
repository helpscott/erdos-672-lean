import Next672.MediumToll
import Next672.OddHeight
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2700000
namespace Next672
open Real Finset
namespace AP
variable (P : AP)

lemma shift_bill (j : ℕ) (hj : j ≤ 2) :
    ∑ i ∈ range (P.n-1), P.bill (i+j) ≤ (bump P.n:ℝ)*log 2 + log (P.n.factorial:ℝ) := by
  have ss : range (j+(P.n-1)) ⊆ range (P.n+1) :=
    range_mono (by have := P.hn; omega)
  have h := (sum_le_sum_of_subset_of_nonneg (f := P.bill) ss (fun i _ _ => P.bill_nn i)).trans P.bill_total
  rw [sum_range_add] at h
  have h₀ : 0 ≤ ∑ i ∈ range j, P.bill i := sum_nonneg (fun i _ => P.bill_nn i)
  have l := (le_add_of_nonneg_left h₀).trans h
  simpa only [Nat.add_comm j] using l

def cost (i : ℕ) : ℝ := 0.45 * P.bill (i+2) + (5/6)*(P.bill i + P.bill (i+1))

lemma sum_cost : ∑ i ∈ range (P.n-1), P.cost i ≤
    (0.45+5/3)*((bump P.n:ℝ)*log 2 + log (P.n.factorial:ℝ)) := by
  have h0 := P.shift_bill 0 (by decide)
  simp only [Nat.add_zero] at h0
  have h1 := P.shift_bill 1 (by decide)
  have h2 := P.shift_bill 2 (by decide)
  unfold cost
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_add_distrib]
  linarith only [h0,h1,h2]

open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Cyclic.Fiber

lemma medium_step {q : ℕ} (hw : P.IsPower q) (hq : needed P.n ≤ q)
    (hn : P.n ≤ 33) (i : ℕ) (hi : i+2 ≤ P.n) :
    7 * P.ht ≤ 397 * log 2 + 7 * log P.n + 60*P.cost i := by
  have h23 := (cert P.n P.hn hn).1.trans hq
  obtain ⟨g,T,U,V,hg,ht,hu,hv,cop,add,tp,up,vp⟩ := P.triple i
  have lt := (P.triple_bounds hi hg ht hu hv tp).1
  have lb := (P.rank_medium hw hq hn).2
  have gt : 0 < g := Nat.pos_of_dvd_of_pos hg (by decide)
  have vt : V ≤ T := by
    apply Nat.le_of_mul_le_mul_left _ gt
    rw [hv,ht]
    unfold term; nlinarith [P.hd]
  have a := arch_C (s:=2 / six.d) (by rw [d_six];norm_num) (by rw [d_six];norm_num)
    tp vp up vt (by omega)
  rw [add_comm ((V:ℝ)^_),d_six] at a
  have ct := cover_cut (P.cover_toll hw h23 hn hi) hg ht (P.term_pos _)
  have cu := cover_scale (P.cover_toll hw h23 hn (i:=i+1) (by omega)) hg hu
    (P.term_pos _) (P.toll_pos _)
  have cv := cover_cut (P.cover_toll hw h23 hn (i:=i) (by omega)) hg hv (P.term_pos _)
  have glob := global_of_spectral (@Spectral.inequality) localBridge
  have eq : (U:ℤ) - V = T := by omega
  have h := rational_bound (f:=6) (r:=5/6) glob valid_six_672 (by rw [d_six]; norm_num)
    (by decide) (by norm_num) (by rw [d_six]; norm_num) (by norm_num) tp up vp cop ct cu cv
    (X:=(U:ℤ)) (Y:=(V:ℤ)) (by simp) (by simp) eq
    (by linarith only [lb,lt,log_two_gt_d9] : 9 ≤ (2/6)*log T + (4/3)*log 2)
    (by rw [d_six];exact a)
  rw [Nat.cast_mul,Nat.cast_ofNat,log_mul (by norm_num)
    (by have := P.toll_pos (i+1); positivity)] at h
  unfold cost bill
  linarith only [h,expense_six,lt,log_two_gt_d9]

theorem medium_false {q : ℕ} (hq : needed P.n ≤ q) (hn : P.n ≤ 33) :
    ¬P.IsPower q := by
  intro hw
  have l := (P.rank_medium hw hq hn).1
  have t := ample P.hn hn
  have r : 0 ≤ (P.n:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast P.n_pos)
  have s : ∑ _i ∈ range (P.n-1), 7 * P.ht ≤
      ∑ i ∈ range (P.n-1), (397 * log 2 + 7 * log P.n + 60*P.cost i) := by
    apply sum_le_sum
    intro i hi
    exact P.medium_step hw hq hn _ (by rw [mem_range] at hi;omega)
  rw [sum_const,sum_add_distrib,sum_const,←mul_sum,card_range,nsmul_eq_mul,nsmul_eq_mul,
    Nat.cast_sub P.n_pos,Nat.cast_one] at s
  linarith only [t,s,P.sum_cost,mul_le_mul_of_nonneg_left l r]

end AP
theorem medium_power {a d k q : ℕ} (ha : 0 < a) (hd : 0 < d) (cop : a.Coprime d)
    (hk : 4 ≤ k) (hk' : k ≤ 34) (hq : AP.needed (k-1) ≤ q) (y : ℕ) :
    (∏ i ∈ range k, (a+i*d)) ≠ y^q := by
  let P : AP := ⟨a,d,k-1,ha,hd,by omega,cop⟩
  intro e
  apply P.medium_false hq (by dsimp [P]; omega)
  exact ⟨y,by simpa [AP.total,AP.term,P,Nat.sub_add_cancel (show 1 ≤ k by omega)] using e⟩

end Next672
#print axioms Next672.medium_power
