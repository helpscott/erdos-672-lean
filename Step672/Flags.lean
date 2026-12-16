import Step672.Lift
import Step672.Power
import OAI.NumberTheory.Beal.Jets.Cast

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Step672
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Spectral OAI.NumberTheory.Beal.Weighted
open OAI.NumberTheory.Transcendence.Arith NumberField Real
open scoped Matrix BigOperators

open scoped Classical
open Finset
open OAI.NumberTheory.Beal.Cyclic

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

def mark (b : Bool) (p : ℕ) : Flag :=
  if p ∈ P.base ∧ 2 ≤ P.e p then active b p (P.e p) (P.idx p) else P.idle

lemma mark_null (b : Bool) (p : ℕ) (hp : p ∉ P.base) : (P.mark b p).Null := by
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

lemma active_fits (b : Bool) (v : FinPlace Gauss) (hp : v.resPrime.val ∈ P.base)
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

lemma mark_fits (b : Bool) : FitsFocus P.a P.d P.n (P.mark b) := by
  intro v
  rw [P.prim_smul]
  apply Flag.Fits.smul _ (by exact_mod_cast P.n_pos.ne')
  unfold mark
  split
  · next h => exact P.active_fits b v h.1 h.2
  · exact P.idle_fits v

theorem local_gain (b : Bool) {q : ℕ} (hw : P.IsPower q) (hq : 2 ≤ q)
    (hb : b = true → 3 ≤ q) (p : ℕ) (hp : p ∈ P.base) :
    let F := P.mark b p
    2*(P.wt p - loss b P.n p) ≤
      F.psi (freq (limitT b P.n) (limit_gt b P.hn)) -
        F.w * F.fee (metric P.n (size P.a P.d P.n)) := by
  dsimp only
  unfold mark
  split
  · next h =>
      apply active_gain b h.2 P.hn (P.idx_le p) _ (size_pos ..)
      exact fun hb' he => P.primary_small hw hp (by have := hb hb'; omega)
  · next h =>
      have hu : ¬ 2 ≤ P.e p := fun h' => h ⟨hp,h'⟩
      have he : P.e p = 1 := by have := P.e_pos hp; omega
      have hl := loss_one b (P.primary_small hw hp (by omega)) (fun h' =>
          P.single_small hw hp (hb h') he)
      have hn : P.idle.Null := ⟨rfl,rfl,rfl⟩
      simp only [wt,he,hl, sub_self, hn.psi_eq_zero,hn.1,zero_mul,mul_zero,le_refl]

end AP
end Step672
