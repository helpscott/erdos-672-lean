import Next672.FeeBonus
import Step672.Necessary
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Next672
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Spectral OAI.NumberTheory.Beal.Weighted
open OAI.NumberTheory.Transcendence.Arith NumberField Real
open OAI.NumberTheory.Beal.Cyclic
open scoped Matrix BigOperators Classical
open Finset
open Step672 (mass mass_nonneg deposit deposit_nonneg metric size metric_det size_pos)

inductive Tier where
  | sq
  | cb
  | hi

namespace Tier
def bound : Tier → ℕ | .sq => 2 | .cb => 3 | .hi => 5
def rate : Tier → ℝ | .sq => 16/3 | .cb => 9/2 | .hi => 25/6
def save : Tier → ℝ | .sq => 0.30 | .cb => 0.48 | .hi => 0.57
def cost : Tier → ℝ | .sq => 1.313 | .cb => 0.86 | .hi => 0.63
def window (b : Tier) (n : ℕ) : ℝ := b.rate * √(n:ℝ)
def depth : Tier → ℕ → ℝ
  | .sq, _ => 1/2
  | .cb, e => if 3≤e then 2/3 else 1/2
  | .hi, e => if 5≤e then 4/5 else if 3≤e then 2/3 else 1/2

def feeRatio : Tier → ℕ → ℝ
  | .sq,_ => 1
  | .cb,e => if 3≤e then 1 else 32/27
  | .hi,e => if 5≤e then 1 else if 3≤e then 27/25 else 32/25

def charge : Tier → ℕ → ℕ → ℝ
  | .sq,n,p => 1.313 * deposit n p
  | .cb,n,p => 0.4 * deposit n p + 0.92 * deposit (n/2) p
  | .hi,n,p => 0.32 * deposit n p + 0.24 * deposit (n/2) p + 0.76 * deposit (n/4) p

variable (b : Tier)
lemma two : 2 ≤ b.bound := by cases b <;> decide
lemma charge_nonneg (n p : ℕ) : 0 ≤ b.charge n p := by
  have := deposit_nonneg n p
  have := deposit_nonneg (n/2) p
  have := deposit_nonneg (n/4) p
  cases b <;> simp only [charge] <;> positivity

lemma depth_bounds (e : ℕ) : 1/2 ≤ b.depth e ∧ b.depth e ≤ 1 := by
  cases b <;> simp only [depth] <;> (try split_ifs) <;> norm_num

lemma depth_le {e : ℕ} (he : 2 ≤ e) : (e:ℝ)*b.depth e ≤ e-1 := by
  have he' : (2:ℝ) ≤ e := by exact_mod_cast he
  have h3 : 3≤e → (3:ℝ) ≤ e := by exact_mod_cast (fun h => h : 3≤e → 3≤e)
  have h5 : 5≤e → (5:ℝ) ≤ e := by exact_mod_cast (fun h => h : 5≤e → 5≤e)
  cases b <;> simp only [depth] <;> (try split_ifs) <;>
    first | linarith | linarith [h5 (by omega)] | linarith [h3 (by omega)]

lemma rate_bounds : 4 ≤ b.rate ∧ b.rate ≤ 16/3 := by cases b <;> norm_num [rate]

lemma window_bounds {n : ℕ} (hn : 10 ≤ n) :
    6 ≤ b.window n ∧ b.window n ≤ 2*n := by
  have hn' : (10:ℝ) ≤ n := by exact_mod_cast hn
  have s : 3 ≤ √(n:ℝ) := (le_sqrt (by norm_num) (by positivity)).mpr (by linarith)
  have m := sq_sqrt (show (0:ℝ)≤n by positivity)
  have t := mul_le_mul_of_nonneg_right b.rate_bounds.1 (sqrt_nonneg (n:ℝ))
  have u := mul_le_mul_of_nonneg_right b.rate_bounds.2 (sqrt_nonneg (n:ℝ))
  unfold window
  constructor <;> nlinarith

lemma window_gt {n : ℕ} (hn : 10 ≤ n) : 1 < b.window n :=
  lt_of_lt_of_le (by norm_num) (b.window_bounds hn).1

lemma fee_log (e n : ℕ) (hn : 10≤n) :
    log (b.window n * (b.depth e * (2-b.depth e))/4) =
    log (n:ℝ)/2 - log (b.feeRatio e) := by
  have eq : b.window n * (b.depth e * (2-b.depth e))/4 =
      √(n:ℝ)/b.feeRatio e := by
    cases b <;> simp only [depth,window,rate,feeRatio] <;> (try split_ifs) <;> ring
  have h : 0 < (n:ℝ) := by positivity
  have hf : 0<b.feeRatio e := by
    cases b <;> simp only [feeRatio] <;> (try split_ifs) <;> norm_num
  rw [eq,log_div (by positivity) hf.ne',log_sqrt h.le]

def active (p e i : ℕ) : Flag where
  mat := !![-(i:ℤ),1; -1,0]
  det := by simp [Matrix.det_fin_two]
  w := 2 * mass p e
  c := mass p e
  d := mass p e * depth b e
  w_nonneg := mul_nonneg (by norm_num) (mass_nonneg ..)
  c_nonneg := mass_nonneg ..
  d_le := mul_le_of_le_one_right (mass_nonneg ..) (by linarith [(depth_bounds b e).2])

/-- Integrate using the library bound at the frequency scaled by 1/T. -/
lemma two_layers (F : Flag) {u T : ℝ} (hT : 6 ≤ T) (ht : 1 < T)
    (hu : 1/2 ≤ u) (hv : u ≤ 1) (hw : F.w = 2*F.c)
    (hd : F.d = F.c*u) :
    2 * F.c ≤ F.psi (freq T ht) - F.w * log (T*(u*(2-u))/4) := by
  have hc := F.c_nonneg
  have ha : (3:ℝ)/4 ≤ u*(2-u) := by nlinarith
  have hu' : 0 < u := by linarith
  have hT' : 0 < T := by linarith
  have hu2 : 0 < 2-u := by linarith
  let ℓ := T*(u*(2-u))/4
  have hl : 1 ≤ ℓ := by unfold ℓ; nlinarith
  have hp : 0 < ℓ := by linarith
  have hd0 : 0 ≤ F.d := by rw [hd]; positivity
  have hdc : 0 ≤ 2*F.c-F.d := by linarith [F.d_le]
  have he : chosenW T (log ℓ) F.c F.d = 2*F.c := by
    have hsq : (chosenW T (log ℓ) F.c F.d)^2 = (2*F.c)^2 := by
      unfold chosenW
      rw [exp_half, exp_neg, exp_log hp, mul_pow, mul_pow, sq_sqrt (by positivity),
        sq_sqrt hT'.le, sq_sqrt (mul_nonneg hd0 hdc)]
      rw [hd]
      unfold ℓ
      field_simp
      ring
    nlinarith [chosenW_nonneg T (log ℓ) F.c F.d]
  have hg : 2*F.c/(T-1) ≤ Shape.score T (log ℓ) F.c F.d := by
    change _ ≤ 2 * (chosenW _ _ _ _ - F.c) / (T-1)
    rw [he]
    exact le_of_eq (by ring)
  have h := (Credible.chosen ht (log_nonneg hl) (hw.trans he.symm) hd0 hg).gain
  rw [mul_div_cancel₀ _ (sub_pos.mpr ht).ne'] at h
  exact h



lemma scale {n : ℕ} (hn : 10≤n) :
    2*log (b.window n) - log ((n:ℝ)/2) -
      2*(eulerMascheroniConstant + log (2*π)) ≤ -2*b.save := by
  have ht : 0 < b.rate := by linarith [b.rate_bounds.1]
  unfold window
  rw [log_mul ht.ne' (by positivity), log_sqrt (by positivity),
    log_div (by positivity) (by norm_num)]
  cases b <;> simp only [rate,save]
  · linarith [Step672.log163,log_two_lt_d9,Step672.gamma_lower]
  · linarith [Step672.log92,log_two_lt_d9,Step672.gamma_lower]
  · have h : log (25/6) < 1.43 := by
      convert Step672.upper (25/6) 143 100 (by norm_num) (by norm_num) (by norm_num) using 1
      norm_num
    linarith [log_two_lt_d9,Step672.gamma_lower]
end Tier
end Next672
#print axioms Next672.Tier.two_layers
#print axioms Next672.Tier.scale
