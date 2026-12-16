import Step672.Metric
import OAI.NumberTheory.Beal.Cyclic.Gain
import OAI.NumberTheory.Beal.Spectral.Basic

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Step672
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Spectral OAI.NumberTheory.Beal.Weighted
open OAI.NumberTheory.Transcendence.Arith NumberField Real
open scoped Matrix BigOperators

open OAI.NumberTheory.Beal.Cyclic

/-- The Boolean parameter is true for exponents at least three. -/
def rate (b : Bool) : ℝ := if b then 9/2 else 16/3
def limitT (b : Bool) (n : ℕ) : ℝ := rate b * √(n:ℝ)
def depth (b : Bool) (e : ℕ) : ℝ := if b = true ∧ 3 ≤ e then 2/3 else 1/2
def mass (p e : ℕ) : ℝ := (e:ℝ) * log p
def deposit (m p : ℕ) : ℝ := if p ≤ m then log p else 0
def loss (b : Bool) (n p : ℕ) : ℝ :=
  if b then (2/5)*deposit n p + (3/5)*deposit (n/2) p else deposit n p

lemma deposit_nonneg (m p : ℕ) : 0 ≤ deposit m p := by
  unfold deposit
  split
  · exact log_natCast_nonneg p
  · exact le_rfl

lemma loss_nonneg (b : Bool) (n p : ℕ) : 0 ≤ loss b n p := by
  have h := deposit_nonneg n p
  have h' := deposit_nonneg (n/2) p
  unfold loss
  split <;> positivity

lemma rate_bounds (b : Bool) : 9/2 ≤ rate b ∧ rate b ≤ 16/3 := by
  cases b <;> norm_num [rate]

lemma limit_bounds (b : Bool) {n : ℕ} (hn : 34 ≤ n) :
    6 ≤ limitT b n ∧ limitT b n < (n:ℝ) := by
  obtain ⟨hl,hu⟩ := rate_bounds b
  have hn' : (34:ℝ) ≤ n := by exact_mod_cast hn
  have hs : (11:ℝ)/2 ≤ √(n:ℝ) := (le_sqrt (by norm_num) (by positivity)).mpr (by linarith)
  have h := sq_sqrt (show (0:ℝ) ≤ n by positivity)
  unfold limitT
  constructor <;> nlinarith

lemma limit_gt (b : Bool) {n : ℕ} (hn : 34 ≤ n) : 1 < limitT b n :=
  lt_of_lt_of_le (by norm_num) (limit_bounds b hn).1

lemma depth_bounds (b : Bool) (e : ℕ) :
    1/2 ≤ depth b e ∧ depth b e ≤ 2/3 := by
  unfold depth
  split <;> norm_num

lemma depth_le (b : Bool) {e : ℕ} (he : 2 ≤ e) :
    (e:ℝ)*depth b e ≤ e-1 := by
  have he' : (2:ℝ) ≤ e := by exact_mod_cast he
  unfold depth
  split
  · next h =>
      have : (3:ℝ) ≤ e := by exact_mod_cast h.2
      linarith
  · linarith

lemma mass_nonneg (p e : ℕ) : 0 ≤ mass p e :=
  mul_nonneg (by positivity) (log_natCast_nonneg p)

def active (b : Bool) (p e i : ℕ) : Flag where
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
    (hu : 1/2 ≤ u) (hv : u ≤ 2/3) (hw : F.w = 2*F.c)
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


/-- For exponents 2 in the odd-exponent branch the shift costs < 1/5. -/
lemma fee_shift (b : Bool) {e n : ℕ} (he : 2 ≤ e) (hn : 34 ≤ n) :
    log (limitT b n * (depth b e * (2-depth b e))/4) =
    log (n:ℝ)/2 - (if b = true ∧ e = 2 then log (32/27) else 0) := by
  have hh : limitT b n * (depth b e * (2-depth b e))/4 =
      √(n:ℝ)/(if b = true ∧ e = 2 then (32:ℝ)/27 else 1) := by
    cases b
    · simp [limitT,rate,depth]; ring
    · by_cases h : e=2
      · subst e; norm_num [limitT, rate, depth]; ring
      · have h3 : 3 ≤ e := by omega
        simp [limitT,rate,depth,h,h3]; ring
  rw [hh]
  have h : 0 < (n:ℝ) := by positivity
  split <;> rw [log_div (by positivity) (by norm_num),log_sqrt h.le]
  simp

lemma active_gain (b : Bool) {p e i n : ℕ} (he : 2 ≤ e) (hn : 34 ≤ n)
    (hi : i ≤ n) (hp : b = true → e = 2 → p ≤ n) {S : ℝ} (hs : 0 < S) :
    let F := active b p e i
    2 * (mass p e - loss b n p) ≤
      F.psi (freq (limitT b n) (limit_gt b hn)) - F.w * F.fee (metric n S) := by
  let F := active b p e i
  have hfee : F.fee (metric n S) ≤ log n/2 :=
    metric_fee_le F (i:=i) rfl rfl (by omega) hi hs
  have h := two_layers F (limit_bounds b hn).1 (limit_gt b hn)
    (depth_bounds b e).1 (depth_bounds b e).2 rfl rfl
  rw [fee_shift b he hn] at h
  have hcost : F.w * (if b = true ∧ e = 2 then log (32/27) else 0)
      ≤ 2 * loss b n p := by
    split
    · next hbe =>
      change 2*mass p e*_ ≤ _
      obtain ⟨rfl,rfl⟩ := hbe
      have hl := log_le_sub_one_of_pos (x := (32:ℝ)/27) (by norm_num)
      have hl' : log ((32:ℝ)/27) ≤ 1/5 := by linarith
      have hn' : deposit n p = log p := ite_eq_left (hp rfl rfl)
      simp only [mass, Nat.cast_ofNat, loss, ite_true, hn']
      nlinarith [mul_le_mul_of_nonneg_left hl' (log_natCast_nonneg p),
        deposit_nonneg (n/2) p]
    · rw [mul_zero]
      exact mul_nonneg (by norm_num) (loss_nonneg ..)
  change 2 * (F.c - loss b n p) ≤ F.psi _ - F.w * F.fee (metric n S)
  linarith only [h,hcost,mul_le_mul_of_nonneg_left hfee F.w_nonneg]

lemma loss_one (b : Bool) {p n : ℕ} (hp : p ≤ n) (hp' : b = true → 2*p ≤ n) :
    mass p 1 = loss b n p := by
  have h : deposit n p = log p := ite_eq_left hp
  cases b
  · simp [mass,loss,h]
  · have h' : deposit (n/2) p = log p := ite_eq_left (by have := hp' rfl; omega)
    simp [mass,loss,h,h']
    ring

end Step672
