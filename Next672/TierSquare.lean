import Next672.TierSquareBig
import Next672.TierOdd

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

open Step672 (frame_spectral)
set_option maxRecDepth 9500
lemma square_charge (S : Finset ℕ) (pr : ∀ p ∈ S, p.Prime)
    {n : ℕ} (hn : 85 ≤ n) (hu : n≤102) :
    ∑ p ∈ S, Tier.sq.charge n p ≤ 1.171*n := by
  have test : ∀ i : Fin 103, 85 ≤ i.val → (primorial i.val)^7 ≤ 2^(9*i.val) :=
    by decide +kernel
  have hi := test ⟨n,by omega⟩ hn
  have h : (primorial n:ℝ)^7 ≤ (2:ℝ)^(9*n) := by exact_mod_cast hi
  have hp : 0 < (primorial n:ℝ) := by exact_mod_cast primorial_pos n
  have he := log_le_log (by positivity) h
  rw [log_pow, log_pow] at he
  push_cast at he
  have u := Step672.deposits_le S pr n
  rw [Chebyshev.theta_eq_log_primorial, Nat.floor_natCast] at u
  simp only [Tier.charge,←mul_sum]
  linarith only [u,he,mul_le_mul_of_nonneg_left log_two_lt_d9.le (Nat.cast_nonneg (α:=ℝ) n),
    Nat.cast_nonneg (α:=ℝ) n]

namespace AP
variable (P : AP)
theorem square_necessary (hw : P.IsPower 2) (hn0 : 85 ≤ P.n)
    (hb : P.BigFactor) (hu : P.n ≤ 102) (h9 : 9 ≤ P.ht) :
    (1.2*P.n-0.02)*P.ht - (21/16)*P.n*log P.n - 1.171*P.n ≤
      (Tier.sq.window P.n - 1)*(P.ht-Tier.sq.save) + log P.n/2 + 2.68 := by
  let b := Tier.sq
  have hq : b.bound ≤ 2 := le_rfl
  have hn : 12 ≤ P.n := by omega
  let I := freq (b.window P.n) (b.window_gt (by omega))
  have hl := sum_le_sum (s:=P.base) (P.local_tier b hw hq hn)
  rw [← mul_sum, sum_sub_distrib] at hl
  have hh := frame_spectral (@Spectral.inequality) P.a P.d P.n P.hd (by omega) P.cop
    I P.base (P.mark b) P.prime (P.mark_null b)
      (P.balanced b hw (b.two.trans hq) hb hn (by omega) h9) (P.mark_fits b)
  rw [← P.cast_top] at hh
  have h := (hl.trans hh).trans (spec_right b hn P.ht)
  exact le_trans (sub_le_sub (P.weighted_mass (by omega))
    (square_charge _ P.prime hn0 hu)) (le_of_mul_le_mul_left h (by norm_num))


lemma log85 : log 85 < 4.4445 := by
  have u := Step672.upper 85 40 9 (by norm_num) (by norm_num) (by norm_num)
  norm_num at u
  linarith

lemma tier_square_ht (hw : P.IsPower 2) (hb : P.BigFactor)
    (hn : 85≤P.n) (hu : P.n≤109) : 10.9 ≤ P.ht := by
  let A : Step672.AP := ⟨P.a,P.d,P.n,P.ha,P.hd,by omega,P.cop⟩
  have w : A.IsPower 2 := hw
  have b : A.BigFactor := hb
  have lo : (85:ℝ)≤A.n := by exact_mod_cast (show 85≤A.n from hn)
  have hi : A.n ≤255 := le_trans (show A.n≤109 from hu) (by decide)
  have e := A.rank_start (r:=42) w b (by decide) (by have : 85≤A.n := hn;omega)
  have p := A.rank_ht (z:=191) w b (by decide) (by decide)
    (by rw [show (Nat.primesLE (191-1)).card=42 by decide +kernel];exact e)
  have h : 10.5 ≤ A.ht := by
    have z := Step672.lower 191 21 4 (by norm_num) (by norm_num) (by norm_num)
    norm_num at p z
    linarith
  have e' := A.rank_next (r:=49) (m:=85) (by norm_num) lo hi (by norm_num) h
    (by norm_num) (by norm_num; linarith [log85])
  have p' := A.rank_ht (z:=229) w b (by decide) (by decide)
    (by rw [show (Nat.primesLE (229-1)).card=49 by decide +kernel];exact e')
  have h' : 10.8 ≤ A.ht := by
    have z := Step672.lower 229 27 5 (by norm_num) (by norm_num) (by norm_num)
    norm_num at p' z
    linarith
  have e'' := A.rank_next (r:=50) (m:=85) (by norm_num) lo hi (by norm_num) h'
    (by norm_num) (by norm_num;linarith [log85])
  have p'' := A.rank_ht (z:=233) w b (by decide) (by decide)
    (by rw [show (Nat.primesLE (233-1)).card=50 by decide +kernel];exact e'')
  have z := Step672.lower 233 109 20 (by norm_num) (by norm_num) (by norm_num)
  norm_num at p'' z
  change 10.9 ≤ A.ht
  linarith

theorem tier_square (hw : P.IsPower 2) (hn : 85 ≤ P.n) (hu : P.n ≤ 109) : False := by
  have hb := P.bigger_square hw (by omega) hu
  have ht := P.tier_square_ht hw hb hn hu
  by_cases lo : 100≤P.n
  · apply P.room .sq hw le_rfl hb (by omega) hu (by linarith)
    have v : log 100 ≤ 4.61 := by
      have z := Step672.upper 10 76 33 (by norm_num) (by norm_num) (by norm_num)
      rw [show (100:ℝ)=10^2 by norm_num,log_pow]
      norm_num at z ⊢
      linarith
    apply tier_point (m:=100) (s:=10) (u:=10) (by norm_num)
      (by exact_mod_cast lo) (by exact_mod_cast hu) _ _ _ _ _ _ v _ _ _ _ ht <;>
      norm_num [Tier.rate,Tier.save,Tier.cost]
  have t := P.square_necessary hw hn hb (by omega) (by linarith)
  apply t.not_gt
  apply tier_point (x:=P.n) (t:=Tier.sq.rate) (m:=85) (s:=9.21) (u:=9.22)
    (b:=Tier.sq.save) (c:=1.171) (by norm_num) (by exact_mod_cast hn)
    (by exact_mod_cast hu) _ _ _ _ _ _ log85.le _ _ _ _ ht <;>
      norm_num [Tier.rate,Tier.save]
end AP
end Next672
#print axioms Next672.AP.tier_square
