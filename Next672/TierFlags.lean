import Next672.Tier
import Next672.BonusMass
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

open Step672 (Gauss focus FitsFocus Balanced target_exists deposits_le)
open Tier
namespace AP
variable (P : AP)
def idle : Flag where
  mat := !![(P.a:ℤ), P.d; -P.a.gcdB P.d, P.a.gcdA P.d]
  det := by
    have h := Nat.gcd_eq_gcd_ab P.a P.d
    rw [P.cop.gcd_eq_one, Nat.cast_one] at h
    simp [Matrix.det_fin_two,sub_eq_add_neg,h.symm]
  w := 0
  c := 0
  d := 0
  w_nonneg := le_rfl
  c_nonneg := le_rfl
  d_le := le_rfl

def mark (b : Tier) (p : ℕ) : Flag :=
  if p ∈ P.base ∧ 2 ≤ P.e p then active b p (P.e p) (P.idx p) else P.idle

lemma mark_null (b : Tier) (p : ℕ) (hp : p ∉ P.base) : (P.mark b p).Null := by
  simp [mark,hp,Flag.Null,idle]

def prim : Fin 2 → Gauss := ![(P.a:Gauss),(P.d:Gauss)]

lemma prim_smul :
    (fun i => (focus Gauss P.a P.d P.n i : Gauss)) = (P.n:Gauss) • P.prim := by
  funext i
  fin_cases i <;> simp [focus,prim]

lemma idle_fits (v : FinPlace Gauss) : P.idle.Fits v P.prim := by
  have h : P.prim = fun i => (1:Gauss)*P.idle.α i + (0:Gauss)*P.idle.β i := by
    funext i
    fin_cases i <;> simp [prim,idle,Flag.α]
  rw [h, Flag.Fits, Flag.slope, Flag.pivot_coords, Flag.cross_coords]
  simp [idle,JBound.zero]

lemma active_fits (b : Tier) (v : FinPlace Gauss) (hp : v.resPrime.val ∈ P.base)
    (he : 2 ≤ P.e v.resPrime.val) :
    (active b v.resPrime.val (P.e v.resPrime.val) (P.idx v.resPrime.val)).Fits v P.prim := by
  let p := v.resPrime.val
  let i := P.idx p
  let F := active b p (P.e p) i
  have hd : (P.d:Gauss) ≠ 0 := by exact_mod_cast P.hd.ne'
  have hpiv : F.pivot P.prim = P.d := by simp [F,active,Flag.pivot,Flag.β,prim]
  have hcr : F.cross P.prim = -(P.term i:Gauss) := by
    simp [F,active,Flag.cross,Flag.α,prim,term]
    ring
  have hsl : F.slope P.prim = -(P.term i:Gauss)/P.d := by rw [Flag.slope,hpiv,hcr]
  have hpl : 0 < log (p:ℝ) := log_pos (by exact_mod_cast (P.prime p hp).one_lt)
  let _inst : Fact p.Prime := ⟨P.prime p hp⟩
  have hval := ((JExact.natCast (p:=p) (P.term_pos i).ne').neg.div_loss
    (JExact.natCast (p:=p) P.hd.ne')).bound
  rw [padicValNat.eq_zero_of_not_dvd (P.not_dvd_step hp), Nat.cast_zero, sub_zero,
    ← Nat.factorization_def _ (P.prime p hp)] at hval
  change F.Fits v P.prim
  rw [Flag.Fits,hpiv,hsl,map_div₀,map_neg,map_natCast,map_natCast]
  refine ⟨hd, ?_⟩
  apply hval.mono
  · change (P.e p:ℝ)*log p/log p ≤ (P.e p:ℝ)
    rw [mul_div_cancel_right₀ _ hpl.ne']
  · change (P.e p:ℝ)*log p*depth b (P.e p)/log p ≤ (P.e p:ℝ)-1
    rw [mul_right_comm,mul_div_cancel_right₀ _ hpl.ne']
    exact depth_le b he

lemma mark_fits (b : Tier) : FitsFocus P.a P.d P.n (P.mark b) := by
  intro v
  rw [P.prim_smul]
  apply Flag.Fits.smul _ (by exact_mod_cast P.n_pos.ne')
  unfold mark
  split
  · next h => exact P.active_fits b v h.1 h.2
  · exact P.idle_fits v

lemma sign_bound (b : Tier) {q : ℕ} (hw : P.IsPower q) (hq : 2 ≤ q)
    (z : Fin 2 → Gauss) (i : ℕ)
    (htgt : ∀ j ≤ P.n, z 0 = -(j:Gauss)*z 1 → j = i)
    (p : ℕ) (hp : p ∈ P.base) :
    P.wt p - deposit P.n p - 2*(if P.idx p = i then P.wt p else 0) ≤
      if (P.mark b p).cross z = 0 then -(P.mark b p).w/2 else (P.mark b p).w/2 := by
  have hw0 := P.wt_nonneg p
  have h0 := deposit_nonneg P.n p
  have hm : 0 ≤ (if P.idx p = i then P.wt p else 0) := by split <;> linarith
  by_cases h : 2 ≤ P.e p
  · have eq : P.mark b p = active b p (P.e p) (P.idx p) := ite_eq_left ⟨hp,h⟩
    rw [eq]
    by_cases hcr : (active b p (P.e p) (P.idx p)).cross z = 0
    · rw [ite_eq_left hcr]
      have he : P.idx p = i := by
        apply htgt _ (P.idx_le p)
        simp [active,Flag.cross,Flag.α] at hcr
        linear_combination -hcr
      rw [ite_eq_left he]
      change _ ≤ -(2*P.wt p)/2
      linarith
    · rw [ite_eq_right hcr]
      change _ ≤ (2*P.wt p)/2
      linarith
  · have he : P.e p = 1 := by have := P.e_pos hp; omega
    have hl : deposit P.n p = P.wt p := by
      have hp' : p ≤ P.n := P.primary_small hw hp (by omega)
      simp [deposit,hp',wt,he,mass]
    have hw' : (P.mark b p).w = 0 := by simp [mark,h,idle]
    simp only [hw',hl, neg_zero, zero_div, ite_self]
    linarith


lemma stable_lower (hn : 12 ≤ P.n) (hn' : P.n≤255) (hL : 2*log P.n ≤ P.ht) (h9 : 9 ≤ P.ht) :
    2*(P.n:ℝ) ≤ (P.n:ℝ)*(P.ht-log P.n) - Chebyshev.theta P.n - 2*P.ht := by
  have h : (12:ℝ) ≤ P.n := by exact_mod_cast hn
  have h1 := Step672.theta256 hn'
  have h2 := mul_le_mul_of_nonneg_left hL (show 0 ≤ (P.n:ℝ) by positivity)
  have h3 := mul_le_mul_of_nonneg_left h9 (show 0 ≤ (P.n:ℝ)-4 by linarith)
  linarith

theorem balanced (b : Tier) {q : ℕ} (hw : P.IsPower q) (hq : 2 ≤ q) (hb : P.BigFactor)
    (hn : 12≤P.n) (hn' : P.n≤255) (h9 : 9≤P.ht) :
    Balanced (freq (b.window P.n) (b.window_gt (by omega))) P.base (P.mark b) := by
  refine ⟨2*P.n, ?_, ?_⟩
  · simp only [Band.width, freq, one_div,inv_inv,inv_one]
    linarith [(window_bounds b (show 10≤P.n by omega)).2]
  intro z hz
  obtain ⟨i,hi,htgt⟩ := target_exists z hz P.n
  have hs := sum_le_sum (s:=P.base) (P.sign_bound b hw hq z i htgt)
  rw [sum_sub_distrib,sum_sub_distrib,← mul_sum] at hs
  apply le_trans _ hs
  linarith only [P.lower_mass, deposits_le _ P.prime P.n, P.wt_at i hi,
    P.stable_lower hn hn' (P.ht_ge_two hw hb hq) h9]


end AP
end Next672
#print axioms Next672.AP.balanced
#print axioms Next672.AP.mark_fits
