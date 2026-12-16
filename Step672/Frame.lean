import OAI.NumberTheory.Beal.Spectral
import OAI.NumberTheory.Beal.Weighted
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Step672
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Spectral OAI.NumberTheory.Beal.Weighted
open OAI.NumberTheory.Transcendence.Arith NumberField Real
open scoped Matrix BigOperators

/-- The height parameter of the integer frame, with S = a² + M² + 2. -/
def size (a d n : ℕ) : ℝ :=
  (a : ℝ)^2 + ((a : ℝ) + n*d)^2 + 2

lemma size_pos (a d n : ℕ) : 0 < size a d n := by
  unfold size
  positivity

/-- The target normalized Gram matrix, before applying the scalar S. -/
def metric (n S : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(n : ℂ)^2 * S, -(n : ℂ)*S; -(n : ℂ)*S, 2*(S : ℂ)]

theorem metric_det (n S : ℝ) : (metric n S).det = (↑((n * S)^2) : ℂ) := by
  simp [Matrix.det_fin_two, metric]
  ring

def frameCount (n : ℕ) := 2*n - 3 + 5

variable (K : Type) [Field K] [NumberField K]

def focus (a d n : ℕ) : Fin 2 → 𝓞 K :=
  ![(n : 𝓞 K) * a, (n : 𝓞 K) * d]

/-- Five distinguished rows, followed by 2n - 3 copies of (1,0). -/
def rows (a d n : ℕ) : Fin (frameCount n) → Fin 2 → 𝓞 K :=
  let M : 𝓞 K := (a : 𝓞 K) + n*d
  Matrix.vecCons (focus K a d n) <|
  Matrix.vecCons ![(n : 𝓞 K)*M,-(a : 𝓞 K)-M] <|
  Matrix.vecCons ![(n : 𝓞 K),-1] <|
  Matrix.vecCons ![(n : 𝓞 K)-1,-1] <|
  Matrix.vecCons ![(1 : 𝓞 K),-1] <| fun _ => ![1,0]

def frame (a d n : ℕ) :
    Matrix (Fin (frameCount n) ⊕ Fin 2) (Fin 2) (𝓞 K) :=
  Matrix.of (Sum.elim (rows K a d n) (fun _ => 0))

def firstRow (n : ℕ) : Fin (frameCount n) ⊕ Fin 2 :=
  .inl ⟨0, by unfold frameCount; omega⟩

omit [NumberField K] in
theorem frame_dummy (a d n : ℕ) (i j : Fin 2) :
    frame K a d n (.inr i) j = 0 := rfl

theorem frame_first (a d n : ℕ) (τ : Gal(K/ℚ)) (i : Fin 2) :
    ((frame K a d n (firstRow n) i : 𝓞 K) : K) = τ (focus K a d n i : K) := by
  change (focus K a d n i : K) = _
  fin_cases i <;> simp [focus]

theorem frame_gram (a d n : ℕ) (hn : 2 ≤ n) (σ : K →+* ℂ) :
    let V := (frame K a d n).map (fun x ↦ σ (x : K))
    (1 + Vᴴ * V) = metric n (size a d n) := by
  have hn' : 3 ≤ 2*n := by omega
  dsimp only
  ext i j : 1
  rw [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_sum_type]
  simp only [Matrix.conjTranspose_apply, Matrix.map_apply, frame, Matrix.of_apply,
    Sum.elim_inl, Sum.elim_inr, Pi.zero_apply]
  unfold rows frameCount
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ]
  fin_cases i <;> fin_cases j <;>
    simp [focus, size, metric, Nat.cast_sub hn'] <;> ring

end Step672
