import Next672.Anchor
import Mathlib.NumberTheory.FLT.Three
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace Next672

/-- Isolated diagonal cubic needed only at lengths 6 and 7. -/
def No150 : Prop :=
  ∀ x y z : ℤ, x≠0 → y≠0 → z≠0 → x^3+y^3=150*z^3 → False

def Coeff (n : ℕ) := n=4 ∨ n=8 ∨ n=12 ∨ n=24 ∨ n=48 ∨ n=240

def NoScaled (q : ℕ) : Prop :=
  ∀ (a : ℕ), Coeff a → ∀ x y z : ℤ, 0<y^q → y^q<x^q →
      (a:ℤ)*(x^q-y^q)=z^q → False

namespace Anchored
variable {n t q : ℕ} {B D : ℤ}

/-- All short asymmetric degrees at once. -/
theorem index_options (a : Anchored q n t B D) (no : NoTriple q)
    (hn : 3 ≤ n) (h : 2*t ≤ n) :
    (indexFac n t = 6 ∧ 3 ≤ n-t) ∨
    (indexFac n t = 2 ∧ 1 ≤ t ∧ 1 ≤ n-t) ∨
    (indexFac n t = 24 ∧ 4 ≤ n-t) ∨
    (indexFac n t = 4 ∧ 2 ≤ t ∧ 1 ≤ n-t) ∨
    (indexFac n t = 12 ∧ 1 ≤ t ∧ 3 ≤ n-t) ∨
    (indexFac n t = 120 ∧ 3 ≤ n-t ∧ (n=5 ∨ n=6)) := by
  have r := a.harmonic no
  have cases : (n=3 ∧ t=0) ∨ (n=3 ∧ t=1) ∨ (n=4 ∧ t=0) ∨ (n=4 ∧ t=1) ∨
      (n=4 ∧ t=2) ∨ (n=5 ∧ t=0) ∨ (n=5 ∧ t=1) ∨ (n=5 ∧ t=2) ∨ (n=6 ∧ t=1) := by omega
  rcases cases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide

theorem cubic_end (a : Anchored 3 n t B D) (hn : 3 ≤ n)
    (h150 : n=5 ∨ n=6 → No150) : False := by
  obtain ⟨j,d,hj,b⟩ := a.orient (by decide)
  obtain ⟨u,un,eu⟩ := b.root
  rcases b.index_options no_cube_ap hn hj with
    ⟨e,h⟩|⟨e,l,h⟩|⟨e,h⟩|⟨e,l,h⟩|⟨e,l,h⟩|⟨e,h,v⟩ <;> rw [e] at eu <;> norm_num at eu
  · obtain ⟨x,nx,_,ex⟩ := b.along 1 (by decide) (by decide) (by decide) (by omega) (by omega)
    obtain ⟨y,ny,_,ey⟩ := b.along 3 (by decide) (by decide) (by decide) (by omega) (by omega)
    exact no_triple_cube (x:=3*x) (y:=-(3*y)) (by simp [nx]) (by simp [ny]) un
      (by linarith only [ex,ey,eu])
  · obtain ⟨x,nx,_,ex⟩ := b.along 1 (by decide) (by decide) (by decide) (by omega) (by omega)
    obtain ⟨y,ny,_,ey⟩ := b.along (-1) (by decide) (by decide) (by decide) (by omega) (by omega)
    exact (fermatLastTheoremFor_iff_int.mp fermatLastTheoremThree) x (-y) u nx
      (neg_ne_zero.mpr ny) un (by linarith only [ex,ey,eu])
  · obtain ⟨x,nx,px,ex⟩ := b.along 1 (by decide) (by decide) (by decide) (by omega) (by omega)
    obtain ⟨y,ny,py,ey⟩ := b.along 4 (by decide) (by decide) (by decide) (by omega) (by omega)
    exact no_cube_ap (4*x) (-(4*y)) u (by simp [nx]) (by simp [ny]) un
      (by intro eq;linarith only [eq,px,py]) (by linarith only [ex,ey,eu])
  · obtain ⟨x,nx,_,ex⟩ := b.along 1 (by decide) (by decide) (by decide) (by omega) (by omega)
    obtain ⟨y,ny,_,ey⟩ := b.along (-2) (by decide) (by decide) (by decide) (by omega) (by omega)
    exact no_triple_cube (x:=2*x) (y:=-(2*y)) (by simp [nx]) (by simp [ny]) un
      (by linarith only [ex,ey,eu])
  · obtain ⟨x,nx,_,ex⟩ := b.along 3 (by decide) (by decide) (by decide) (by omega) (by omega)
    obtain ⟨y,ny,_,ey⟩ := b.along (-1) (by decide) (by decide) (by decide) (by omega) (by omega)
    exact no_triple_cube (x:=3*x) (y:=-(3*y)) (by simp [nx]) (by simp [ny]) un
      (by linarith only [ex,ey,eu])
  · obtain ⟨x,nx,_,ex⟩ := b.along 1 (by decide) (by decide) (by decide) (by omega) (by omega)
    obtain ⟨y,ny,_,ey⟩ := b.along 3 (by decide) (by decide) (by decide) (by omega) (by omega)
    exact h150 v (30*x) (-(30*y)) u (by simp [nx]) (by simp [ny]) un
      (by linarith only [ex,ey,eu])

theorem scaled_end (a : Anchored q n t B D) (hn : 3 ≤ n) (ho : Odd q)
    (nt : NoTriple q) (ns : NoScaled q) : False := by
  obtain ⟨j,d,hj,b⟩ := a.orient ho
  have z := b.index_options nt hn hj
  have ca : Coeff (2*indexFac n j) := by unfold Coeff;omega
  obtain ⟨u,_,eu⟩ := b.root
  obtain ⟨x,_,_,ex⟩ := b.along 1 (by decide) (by decide) (by decide) (by omega) (by omega)
  obtain ⟨y,_,py,ey⟩ := b.along 2 (by decide) (by decide) (by decide) (by omega) (by omega)
  have e : 2*(x^q-y^q)=B := by omega
  apply ns _ ca x y u (by omega) (by have := b.pos;omega)
  push_cast
  rw [mul_comm (2:ℤ),mul_assoc,e,eu]
end Anchored

namespace AP
variable (P : AP)

theorem cubic_pattern {t : ℕ} (hw : P.IsPower 3) (hp : P.Pattern 3 t)
    (h150 : P.n=5 ∨ P.n=6 → No150) : False := by
  rcases le_or_gt t P.n with h|h
  · exact (P.anchored hw hp h (by decide) (by decide)).cubic_end P.hn h150
  · exact P.pure_impossible hw hp h (by decide) no_cube_ap

theorem odd_pattern {t q : ℕ} (hw : P.IsPower q) (hp : P.Pattern q t)
    (hq : 3 ≤ q) (ho : Odd q) (nt : NoTriple q) (ns : NoScaled q) : False := by
  rcases le_or_gt t P.n with h|h
  · exact (P.anchored hw hp h hq ho).scaled_end P.hn ho nt ns
  · exact P.pure_impossible hw hp h (by omega) nt
end AP
end Next672
#print axioms Next672.AP.cubic_pattern
#print axioms Next672.AP.odd_pattern
