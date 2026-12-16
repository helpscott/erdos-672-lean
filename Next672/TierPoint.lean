import Next672.TierBound
import Step672.Rank
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Next672
open Real

lemma xlog109 {x m : ℝ} (hm : 0 < m) (hx : m ≤ x) (hu : x ≤ 109) :
    x*log x - m*log m ≤ 5.7*(x-m) := by
  have hl := mul_le_mul_of_nonneg_left (Step672.log_inc hm hx) hm.le
  rw [mul_div_cancel₀ _ hm.ne'] at hl
  have hh := (log_le_log (hm.trans_le hx) hu).trans Step672.log109.le
  linarith only [hl, mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hx)]

def GapRoom (t h c b x : ℝ) : Prop :=
    (t*√x-1)*(h-b) + log x/2 + 2.68 <
      (1.2*x-0.02)*h - (21/16)*x*log x - c*x

lemma tier_point {m t h c b s u v x L : ℝ}
    (hm : 0 < m) (hx : m ≤ x) (hupp : x ≤ 109) (ht : 0 ≤ t) (hb : b ≤ h)
    (hs : 0 < s) (hs' : s^2 ≤ m) (hu : 0 ≤ u) (hu' : m ≤ u^2) (hv : log m ≤ v)
    (hmass : t*u-1 ≤ 1.2*m-0.02) (hh : t ≤ 2.4*s)
    (hstart : (t*u-1)*(h-b)+v/2+2.68 < (1.2*m-0.02)*h-(21/16)*m*v-c*m)
    (hslope : (21/16)*5.7+1/(2*m)+t*(h-b)/(2*s) ≤ 1.2*h-c)
    (hL : h ≤ L) : GapRoom t L c b x := by
  have lt : 0 ≤ t*(L-b) := mul_nonneg ht (by linarith)
  have start : (t*√m-1)*(L-b)+log m/2+2.68 <
      (1.2*m-0.02)*L-(21/16)*m*log m-c*m := by
    have sm := sqrt_le_iff.mpr (show 0 ≤ u ∧ m ≤ u^2 from ⟨hu,hu'⟩)
    linarith only [hstart,hv,mul_le_mul_of_nonneg_left sm lt,mul_le_mul_of_nonneg_left hv hm.le,
      mul_le_mul_of_nonneg_right hmass (sub_nonneg.mpr hL)]
  have slope : (21/16)*5.7+1/(2*m)+t*(L-b)/(2*s) ≤ 1.2*L-c := by
    have e : t*(L-h)/(2*s) ≤ 1.2*(L-h) := by
      rw [div_le_iff₀ (by positivity)]
      linarith only [mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr hL)]
    rw [show t*(L-b)=t*(h-b)+t*(L-h) by ring,add_div]
    linarith only [hslope,e]
  have hsec : 2*s*(√x-√m) ≤ x-m := by
    have hs0 : s ≤ √m := (le_sqrt hs.le hm.le).mpr hs'
    have hsm : √m ≤ √x := sqrt_le_sqrt hx
    have h' := mul_nonneg (sub_nonneg.mpr hs0) (sub_nonneg.mpr hsm)
    nlinarith only [h',sq_nonneg (√x-√m),sq_sqrt hm.le,sq_sqrt (hm.trans_le hx).le]
  have hq : t*(L-b)*(√x-√m) ≤ t*(L-b)/(2*s)*(x-m) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hsec lt]
  have hl : log x/2-log m/2 ≤ 1/(2*m)*(x-m) := by
    rw [div_mul_eq_mul_div,one_mul,←sub_div,div_mul_eq_div_div_swap]
    exact div_le_div_of_nonneg_right (Step672.log_inc hm hx) (by norm_num)
  have hst := mul_le_mul_of_nonneg_right slope (sub_nonneg.mpr hx)
  unfold GapRoom
  linarith only [start,xlog109 hm hx hupp,hl,hq,hst]

theorem AP.room (P : AP) (b : Tier) {q : ℕ} (hw : P.IsPower q) (hq : b.bound ≤ q)
    (hb : P.BigFactor) (hn : 12 ≤ P.n) (hu : P.n ≤ 109) (h9 : 9 ≤ P.ht)
    (ok : GapRoom b.rate P.ht b.cost b.save P.n) : False :=
  ok.not_ge (P.tier_necessary b hw hq hb hn (by omega) h9)
end Next672
#print axioms Next672.tier_point
#print axioms Next672.AP.room
