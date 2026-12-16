import Next672.TierFlags
import Next672.TierCost
import OAI.NumberTheory.Beal.SpectralBound.Inequality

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

open Step672 (comparison_fee frame_spectral)
open Tier

lemma spec_right (b : Tier) {n : ℕ} (hn : 12 ≤ n) (L : ℝ) :
    let T := b.window n
    let I := freq T (b.window_gt (by omega))
    I.width * (2*L - log ((n:ℝ)/2) + 2*I.len + 4*theta I) ≤
      2*((T-1)*(L-b.save) + log n/2 + 2.68) := by
  let T := b.window n
  let I := freq T (b.window_gt (by omega))
  have ht : 1<T := b.window_gt (by omega)
  have hle : log T ≤ 1.68+log n/2 := by
    have g : 0 < b.rate := by linarith [b.rate_bounds.1]
    unfold T window
    rw [log_mul g.ne' (by positivity),log_sqrt (by positivity)]
    exact add_le_add_left (le_trans (log_le_log g b.rate_bounds.2) Step672.log163.le) _
  have hw : I.width = T-1 := by simp [I,Band.width,freq]
  have hl : I.len = log T := by simp [I,Band.len,freq]
  have hθ : 4 * theta I =
      2*(T/(T-1)*log T-log (T-1) - (eulerMascheroniConstant+log (2*π))) := by
    have hlog : log (2*π*exp 1) = log (2*π) + 1 := by
      rw [log_mul (by positivity) (by positivity), log_exp]
    simp only [theta,I,freq,one_div,inv_inv,hlog]
    ring
  change I.width * (2*L - _ + 2*I.len + 4*theta I) ≤ _
  rw [hw,hl,hθ]
  have h := mul_le_mul_of_nonneg_left (b.scale (show 10≤n by omega)) (sub_pos.mpr ht).le
  unfold T at *
  linarith only [h, hle, comparison_fee ht]

namespace AP
variable (P : AP)

theorem local_tier (b : Tier) {q : ℕ} (hw : P.IsPower q) (hq : b.bound ≤ q)
    (hn : 12 ≤ P.n) (p : ℕ) (hp : p ∈ P.base) :
    let F := P.mark b p
    2*((1+bonus P.n (P.idx p))*P.wt p-b.charge P.n p) ≤
      F.psi (freq (b.window P.n) (b.window_gt (by omega))) -
        F.w * F.fee (metric P.n (size P.a P.d P.n)) := by
  dsimp only
  unfold mark
  split
  · next h =>
      let F := b.active p (P.e p) (P.idx p)
      have t := Tier.two_layers F (b.window_bounds (show 10≤P.n by omega)).1
        (b.window_gt (by omega)) (b.depth_bounds (P.e p)).1 (b.depth_bounds _).2 rfl rfl
      rw [b.fee_log _ _ (by omega)] at t
      have c := P.active_cost b hw hq hp h.2
      have a := fee_bonus F (i:=P.idx p) rfl rfl P.n_pos (P.idx_le p)
        (size_pos P.a P.d P.n)
      have r := mul_le_mul_of_nonneg_left a F.w_nonneg
      change 2*P.wt p ≤ F.psi _ - 2*P.wt p*(log P.n/2-log (b.feeRatio (P.e p))) at t
      change 2*P.wt p * _ ≤ 2*P.wt p * _ at r
      change _ ≤ F.psi _ - 2*P.wt p*_
      linarith only [t,c,r]
  · next h =>
      have hu : ¬ 2 ≤ P.e p := fun h' => h ⟨hp,h'⟩
      have he : P.e p = 1 := by have := P.e_pos hp;omega
      have hl := P.idle_cost b hw hq hn hp he
      have hz : P.idle.Null := ⟨rfl,rfl,rfl⟩
      rw [hz.psi_eq_zero,hz.1,zero_mul]
      linarith only [hl]

theorem tier_necessary (b : Tier) {q : ℕ} (hw : P.IsPower q) (hq : b.bound ≤ q)
    (hb : P.BigFactor) (hn : 12 ≤ P.n) (hu : P.n ≤ 255) (h9 : 9 ≤ P.ht) :
    (1.2*P.n-0.02)*P.ht - (21/16)*P.n*log P.n - b.cost*P.n ≤
      (b.window P.n - 1)*(P.ht-b.save) + log P.n/2 + 2.68 := by
  let I := freq (b.window P.n) (b.window_gt (by omega))
  have hl := sum_le_sum (s:=P.base) (P.local_tier b hw hq hn)
  rw [← mul_sum, sum_sub_distrib] at hl
  have hh := frame_spectral (@Spectral.inequality) P.a P.d P.n P.hd (by omega) P.cop
    I P.base (P.mark b) P.prime (P.mark_null b)
      (P.balanced b hw (b.two.trans hq) hb hn hu h9) (P.mark_fits b)
  rw [← P.cast_top] at hh
  have h := (hl.trans hh).trans (spec_right b hn P.ht)
  exact le_trans (sub_le_sub (P.weighted_mass (by omega))
    (charge_total b _ P.prime hu)) (le_of_mul_le_mul_left h (by norm_num))

end AP
end Next672
#print axioms Next672.AP.tier_necessary
