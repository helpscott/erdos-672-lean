import Step672.Necessary

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Step672
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Spectral OAI.NumberTheory.Beal.Weighted
open OAI.NumberTheory.Transcendence.Arith NumberField Real
open scoped Matrix BigOperators

/-- Secant estimates suffice in place of differentiation. -/
lemma log_inc {x m : ℝ} (hm : 0 < m) (hx : m ≤ x) :
    log x - log m ≤ (x-m)/m := by
  have h := log_le_sub_one_of_pos (div_pos (hm.trans_le hx) hm)
  rw [log_div (hm.trans_le hx).ne' hm.ne'] at h
  rwa [sub_div,div_self hm.ne']

lemma xlog_inc {x m : ℝ} (hm : 0 < m) (hx : m ≤ x) (hu : x ≤ 256) :
    x*log x - m*log m ≤ 7*(x-m) := by
  have hl := mul_le_mul_of_nonneg_left (log_inc hm hx) hm.le
  rw [mul_div_cancel₀ _ hm.ne'] at hl
  have hh := (log_le_log (hm.trans_le hx) hu).trans log256.le
  linarith only [hl, mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hx)]

namespace AP
variable (P : AP)

lemma rank_start {q r : ℕ} (hw : P.IsPower q) (hb : P.BigFactor)
    (hq : 1 < q) (hr : q*r ≤ (q-1)*P.n) :
    r < P.base.card := by
  have hq' : 0 < (q:ℝ) := by positivity
  have hn : 0 < (P.n:ℝ) := by exact_mod_cast P.n_pos
  have h1 := P.ht_gt hw hb (by omega)
  by_contra! hh
  have he : q*P.base.card ≤ (q-1)*P.n :=
    le_trans (Nat.mul_le_mul_left q hh) hr
  have he' : (q:ℝ)*(P.base.card:ℝ) ≤ ((q:ℝ)-1)*P.n := by
    have hh := Nat.cast_le (α:=ℝ) |>.mpr he
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hq.le,Nat.cast_one] at hh
    exact hh
  linarith only [mul_lt_mul_of_pos_left h1 hn,
    mul_le_mul_of_nonneg_right he' P.ht_pos.le,
    mul_le_mul_of_nonneg_left P.card_lower hq'.le]

lemma rank_next {r : ℕ} {m h : ℝ}
    (hm : 0 < m) (hmin : m ≤ P.n) (hu : P.n ≤ 255)
    (h₀ : 7 ≤ h) (hL : h ≤ P.ht) (hr : (r:ℝ) ≤ m) (ht : m*log m < (m-r)*h) :
    r < P.base.card := by
  have hlog := xlog_inc hm hmin (by exact_mod_cast (show P.n ≤ 256 by omega))
  by_contra! hh
  have hcard : (P.base.card:ℝ) ≤ r := by exact_mod_cast hh
  have h1 := mul_le_mul_of_nonneg_right hcard P.ht_pos.le
  have h2 := mul_le_mul_of_nonneg_left hL (show (0:ℝ) ≤ (P.n:ℝ)-r by linarith)
  have h3 := mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr hmin)
  linarith only [h1,h2,h3,P.card_lower,hlog,ht]

theorem square_height (hw : P.IsPower 2) (hb : P.BigFactor)
    (hm : 109 ≤ P.n) (hu : P.n ≤ 255) : 11.4 ≤ P.ht := by
  have h0 := P.rank_start (r:=54) hw hb (by norm_num) (by omega)
  have h1 := P.rank_ht (z:=257) hw hb (by norm_num) (by norm_num) (by rw [primeCount256]; exact h0)
  norm_num at h1
  have h2 : 11 ≤ P.ht := by linarith [log257]
  have h3 := P.rank_next (r:=62) (m:=109) (by norm_num) (by exact_mod_cast hm) hu
    (by norm_num) h2 (by norm_num) (by norm_num; linarith [log109])
  have h4 := P.rank_ht (z:=307) hw hb (by norm_num) (by norm_num) (by rw [primeCount306]; exact h3)
  norm_num at h4
  linarith [log307]

theorem cube_height (hw : P.IsPower 3) (hb : P.BigFactor)
    (hm : 38 ≤ P.n) (hu : P.n ≤ 255) : 14 ≤ P.ht := by
  have h0 := P.rank_start (r:=25) hw hb (by norm_num) (by omega)
  have h1 := P.rank_ht (z:=101) hw hb (by norm_num) (by norm_num) (by rw [primeCount100]; exact h0)
  norm_num at h1
  have h2 : 13.8 ≤ P.ht := by linarith [log101]
  have h3 := P.rank_next (r:=27) (m:=38) (by norm_num) (by exact_mod_cast hm) hu
    (by norm_num) h2 (by norm_num) (by norm_num; linarith [log38])
  have h4 := P.rank_ht (z:=107) hw hb (by norm_num) (by norm_num) (by rw [primeCount106]; exact h3)
  norm_num at h4
  linarith [log107]

theorem high_height {q : ℕ} (hw : P.IsPower q) (hb : P.BigFactor)
    (hq : 5 ≤ q) : 17.5 ≤ P.ht := by
  have h1 : log 34 ≤ log P.n := log_le_log (by norm_num) (by exact_mod_cast P.hn)
  have h2 : (5:ℝ) ≤ q := by exact_mod_cast hq
  linarith only [P.ht_gt hw hb (by omega), log34low,h1,
    mul_le_mul_of_nonneg_right h2 (log_natCast_nonneg P.n)]

end AP
end Step672
