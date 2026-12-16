import Next672.Short

/-! The target fee in the interior of the arithmetic progression is strictly
less than its endpoint value. Keep the first two logarithmic terms. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace Next672
open Finset Real
open Step672 (metric metric_det metric_quad)
open OAI.NumberTheory.Beal.Spectral

def sag (n i : ℕ) : ℝ := (i:ℝ) * ((n:ℝ)-i) / (n:ℝ)^2
def bonus (n i : ℕ) : ℝ := sag n i + (sag n i)^2

lemma sag_bounds {n i : ℕ} (hn : 0<n) (hi : i≤n) : 0 ≤ sag n i ∧ sag n i ≤ 1/4 := by
  have hei : (i:ℝ) ≤ n := by exact_mod_cast hi
  unfold sag
  constructor
  · exact div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hei)) (by positivity)
  · rw [div_le_iff₀ (by positivity)]; nlinarith only [sq_nonneg ((n:ℝ)-2*i)]

lemma bonus_bounds {n i : ℕ} (hn : 0<n) (hi : i≤n) :
    0 ≤ bonus n i ∧ bonus n i ≤ 5/16 := by
  have h := sag_bounds hn hi
  unfold bonus
  constructor <;> nlinarith

lemma log_bonus {u : ℝ} (ha : 0≤u) (hb : u≤1/4) :
    log (1-2*u) / 2 ≤ -(u+u^2) := by
  have he : |2*u| < 1 := by rw [abs_of_nonneg (by positivity : 0≤2*u)];linarith
  have h := sum_le_hasSum (range 2) (fun i _ => by positivity)
    (Real.hasSum_pow_div_log_of_abs_lt_one he)
  norm_num [sum_range_succ] at h
  linarith

lemma fee_bonus (F : Flag) {i n : ℕ} {S : ℝ} (hx : F.α 0 = -(i : ℤ)) (hy : F.α 1 = 1)
    (hn : 0 < n) (hi : i ≤ n) (hs : 0 < S) :
    F.fee (metric n S) ≤ log n / 2 - bonus n i := by
  have hn' : 0 < (n:ℝ) := by positivity
  let Q := (i:ℝ)^2 + ((n:ℝ)-i)^2
  obtain ⟨ha,hb⟩ := sag_bounds hn hi
  have e : Q = (n:ℝ)^2*(1-2*sag n i) := by
    unfold Q sag; field_simp;ring
  have h₀ : 0 < 1-2*sag n i := by linarith
  have hq : 0<Q := by rw [e];positivity
  have hl : log Q = 2*log n + log (1-2*sag n i) := by
    rw [e,log_mul (by positivity) h₀.ne',log_pow];norm_num
  unfold Flag.fee
  dsimp only
  rw [metric_det, metric_quad F hx hy, Complex.norm_of_nonneg (sq_nonneg _),
    Complex.norm_of_nonneg]
  · change log (((n:ℝ)*S)^2) / 4 + log ((Q*S)/((n:ℝ)*S)^2) / 2 ≤ _
    rw [log_div (by positivity) (by positivity),log_pow,log_mul hn'.ne' hs.ne',
      log_mul hq.ne' hs.ne',hl]
    unfold bonus
    norm_num
    linarith only [log_bonus ha hb]
  · exact le_of_lt (div_pos (mul_pos hq hs) (by positivity))

lemma moments (n : ℕ) :
    (∑ i ∈ range (n+1), (i:ℝ)) = (n:ℝ)*(n+1)/2 ∧
    (∑ i ∈ range (n+1), (i:ℝ)^3) = (n:ℝ)^2*(n+1)^2/4 ∧
    (∑ i ∈ range (n+1), (i:ℝ)^4) =
      (n:ℝ)*(n+1)*(2*n+1)*(3*(n:ℝ)^2+3*n-1)/30 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ _ (n+1),sum_range_succ _ (n+1),sum_range_succ _ (n+1),
      ih.1,ih.2.1,ih.2.2]
    push_cast
    exact ⟨by ring,by ring,by ring⟩

lemma bonus_sum (n : ℕ) (hn : 10 ≤ n) :
    ((n:ℝ)/5-0.02) ≤ ∑ i ∈ range (n+1), bonus n i := by
  have hx : 10 ≤ (n:ℝ) := by exact_mod_cast hn
  have he : 0 < (n:ℝ) := by linarith
  have e : (∑ i ∈ range (n+1), bonus n i)*(n:ℝ)^4 =
      (n:ℝ)^5/5 - (n:ℝ)^3/6 - (n:ℝ)/30 := by
    rw [sum_mul]
    have t (i : ℕ) : bonus n i*(n:ℝ)^4 =
        (i:ℝ)*(n:ℝ)^3 - (i:ℝ)^3*(2*n)+(i:ℝ)^4 := by
      unfold bonus sag
      field_simp;ring
    simp only [t,sum_add_distrib,sum_sub_distrib,←sum_mul,(moments n).1,
      (moments n).2.1,(moments n).2.2]
    ring
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ)<(n:ℝ)^4)
  rw [e]
  have h : (n:ℝ) ≤ (n:ℝ)^3 := by
    simpa using pow_le_pow_right₀ (show (1:ℝ)≤n by linarith) (by decide : 1≤3)
  linarith only [h,mul_le_mul_of_nonneg_right hx (by positivity : (0:ℝ) ≤ (n:ℝ)^3)]

end Next672
#print axioms Next672.fee_bonus
#print axioms Next672.bonus_sum
