import Step672.Metric
import Mathlib.NumberTheory.NumberField.Cyclotomic.Embeddings

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Step672
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Spectral OAI.NumberTheory.Beal.Weighted
open OAI.NumberTheory.Transcendence.Arith NumberField Real
open scoped Matrix BigOperators

/-- Use the fourth cyclotomic field solely to meet the base field assumptions. -/
abbrev Gauss := CyclotomicField 4 ℚ

lemma total_sum (K : Type) [Field K] [NumberField K]
    {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    (f : ℕ → ℝ) (hz : ∀ p ∉ S, f p = 0) :
    Total (fun v : FinPlace K => f v.resPrime.val) (∑ p ∈ S, f p) := by
  let g (p : Nat.Primes) := f p.val
  let R : Finset Nat.Primes := S.subtype Nat.Prime
  have hg : Function.support g ⊆ (R : Set Nat.Primes) := by
    intro p hp
    exact (Finset.mem_subtype (p:=Nat.Prime) (s:=S) (a:=⟨p.val,p.property⟩)).mpr
      (Classical.byContradiction fun hn => hp (hz p.val hn))
  have h := total_resPrime K (f := g) (R.finite_toSet.subset hg)
  rw [finsum_eq_sum_of_support_subset _ hg, show
      ∑ p ∈ R, g p = ∑ p ∈ S, f p from
        Finset.sum_subtype_of_mem f hS] at h
  exact h

lemma total_focus (K : Type) [Field K] [NumberField K]
    (a d n : ℕ) (hc : a.Coprime d) :
    Total (fun v : FinPlace K => delta v (fun i => (focus K a d n i : K))) (log n) := by
  have hv (v : FinPlace K) : max (v.abv (a:K)) (v.abv (d:K)) = 1 := by
    have hle (x : ℕ) : v.abv (x:K) ≤ 1 := by simpa using v.abv_le_one (x : 𝓞 K)
    refine (max_le (hle a) (hle d)).antisymm ?_
    by_contra! hx
    rw [max_lt_iff] at hx
    have dvd (j : ℕ) (h : v.abv (j:K) < 1) : v.resPrime.val ∣ j :=
      (v.natCast_mem j).mp ((v.abv_lt_one_iff _).mp (by simpa using h))
    exact (Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨_,v.resPrime.property,dvd a hx.1,dvd d hx.2⟩) hc
  have hh := (total_log (n:K)).neg
  simp only [map_natCast,Complex.norm_natCast,Finset.expect_const Finset.univ_nonempty,neg_neg] at hh
  apply hh.congr
  intro v
  simp only [delta, focus, Matrix.cons_val_zero, Matrix.cons_val_one]
  have h := congrArg (fun z => v.abv (n:K) * z) (hv v)
  rw [mul_one, mul_max_of_nonneg _ _ (v.abv.nonneg _)] at h
  simp [h]

open scoped Classical

/-- The finite form of the precise stability test in the source theorem. -/
def Balanced (I : Band) (S : Finset ℕ) (F : ℕ → Flag) : Prop :=
  ∃ ρ > I.width, ∀ z : Fin 2 → Gauss, z ≠ 0 →
    ρ ≤ ∑ p ∈ S, if (F p).cross z = 0 then -(F p).w/2 else (F p).w/2

def FitsFocus (a d n : ℕ) (F : ℕ → Flag) : Prop :=
  ∀ v : FinPlace Gauss,
    (F v.resPrime.val).Fits v (fun i => (focus Gauss a d n i : Gauss))

theorem frame_spectral (hsi : SpectralInequality)
    (a d n : ℕ) (hd : 0 < d) (hn : 2 ≤ n) (hc : a.Coprime d)
    (I : Band) (S : Finset ℕ) (F : ℕ → Flag)
    (hS : ∀ p ∈ S, p.Prime) (hnull : ∀ p ∉ S, (F p).Null)
    (hst : Balanced I S F) (hfits : FitsFocus a d n F) :
    ∑ p ∈ S, ((F p).psi I - (F p).w * (F p).fee (metric n (size a d n))) ≤
      I.width * (2*log ((a:ℝ)+n*d) - log ((n:ℝ)/2) + 2*I.len + 4*theta I) := by
  let hcyc : IsCyclotomicExtension {4} ℚ Gauss := CyclotomicField.isCyclotomicExtension 4 ℚ
  let gal : IsGalois ℚ Gauss := IsCyclotomicExtension.isGalois {4} ℚ Gauss
  let tc : IsTotallyComplex Gauss :=
    IsCyclotomicExtension.Rat.isTotallyComplex (n:=4) Gauss (by norm_num)
  let flags (v : FinPlace Gauss) := F v.resPrime.val
  have st : Stable I flags := by
    obtain ⟨ρ,hρ,h⟩ := hst
    refine ⟨ρ,hρ,fun z hz => ?_⟩
    let f (p : ℕ) := if (F p).cross z = 0 then -(F p).w/2 else (F p).w/2
    have hz' : ∀ p ∉ S, f p = 0 := by
      intro p hp
      simp [f, (hnull p hp).1]
    exact (h z hz).trans_eq (total_sum Gauss hS f hz').eq.symm
  have fin : {v | ¬ (flags v).Null}.Finite := by
    classical
    let f (p : ℕ) : ℝ := if p ∈ S then 1 else 0
    have ft := (total_sum Gauss hS f (by intro p hp; simp [f,hp])).finite
    apply Set.Finite.subset ft
    intro v hv
    have : v.resPrime.val ∈ S := Classical.byContradiction fun he => hv (hnull _ he)
    simp [Function.mem_support, f, this]
  have hx : focus Gauss a d n ≠ 0 := by
    intro h
    have := congrFun h 1
    have hn0 : n ≠ 0 := by omega
    simp [focus,hn0,hd.ne'] at this
  let s : Input Gauss := {
    band := I, x := focus Gauss a d n, x_ne_zero := hx
    flag := flags, fits := hfits, stable := st, finite := fin
    m := frameCount n, L := frame Gauss a d n
    slot := fun _ => firstRow n, slot_eq := frame_first Gauss a d n
    Ldummy := frame_dummy Gauss a d n }
  have hX (σ : Gauss →+* ℂ) : s.Xi σ = metric n (size a d n) := frame_gram Gauss a d n hn σ
  have hj : s.j = log ((n:ℝ) * size a d n) := by
    unfold Input.j
    simp only [hX,metric_det,Complex.norm_of_nonneg (sq_nonneg _),log_pow,
      Finset.expect_const Finset.univ_nonempty]
    norm_num
  have hs (v : FinPlace Gauss) :
      s.S v = (flags v).fee (metric n (size a d n)) := by
    unfold Input.S
    simp only [hX, Finset.expect_const Finset.univ_nonempty]
    rfl
  let f (p : ℕ) := (F p).psi I - (F p).w * (F p).fee (metric n (size a d n))
  have f0 : ∀ p ∉ S, f p = 0 := by
    intro p hp
    obtain ⟨hw,hc',hd'⟩ := hnull p hp
    simp [f, Flag.psi, hw,hc',hd']
  have tot := (total_sum Gauss hS f f0).add ((total_focus Gauss a d n hc).mul (2*I.width))
  have hs' : Total
      (fun v => (s.flag v).psi s.band + 2*s.band.width*s.δ v - (s.flag v).w*s.S v)
      ((∑ p ∈ S, f p) + 2*I.width*log n) := by
    apply tot.congr
    intro v
    rw [hs]
    change (_ - _) + _ = _
    simp only [Input.δ, s, flags]
    ring
  have h := hsi s
  unfold Input.Bound at h
  change wsum (fun v => (s.flag v).psi s.band + 2*s.band.width*s.δ v - (s.flag v).w*s.S v) ≤ _ at h
  rw [hs'.eq,hj] at h
  change (∑ p ∈ S, f p) + 2*I.width*log n ≤ I.width *
    (log ((n:ℝ)*size a d n) + 2*I.len + 4*theta I) at h
  change (∑ p ∈ S, f p) ≤ _
  linarith only [h, mul_le_mul_of_nonneg_left (metric_height a d n hd hn) I.width_pos.le]

end Step672
