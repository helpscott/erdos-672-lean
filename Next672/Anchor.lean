import Next672.Patterns
import Next672.Primitive

/-! The common-index patterns force an arithmetic progression on three
signed powers at reciprocal indices, except for explicitly small lengths. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Next672

structure Anchored (q n t : ℕ) (B D : ℤ) : Prop where
  pos : 0 < B
  bound : t ≤ n
  root : ∃ z : ℤ, z ≠ 0 ∧ (indexFac n t : ℤ)*B = z^q
  along : ∀ h : ℤ, h ≠ 0 → -6 ≤ h → h ≤ 6 → -(t:ℤ) ≤ h → h ≤ (n:ℤ)-t →
    ∃ x : ℤ, x ≠ 0 ∧ 0 < h*x^q ∧ h*x^q = B+h*D

namespace AP
variable (P : AP)

lemma cast_at {t i : ℕ} {h : ℤ} (e : (i:ℤ) = t+h) :
    (P.term i:ℤ) = P.term t + h*P.d := by
  rw [term,term];push_cast;rw [e];ring

theorem anchored {q t : ℕ} (hw : P.IsPower q) (hp : P.Pattern q t)
    (ht : t ≤ P.n) (hq : 3 ≤ q) (ho : Odd q) :
    Anchored q P.n t (P.term t) P.d := by
  have a := P.term_pos t
  refine ⟨by exact_mod_cast a,ht,?_,?_⟩
  · obtain ⟨z,hz⟩ := P.central hw hp ht
    have e : 0 < z^q := hz ▸ Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos t)
      (Nat.factorial_pos (P.n-t))) a
    have nz : z ≠ 0 := by
      intro h
      rw [h,zero_pow (by omega)] at e
      omega
    exact ⟨z,by exact_mod_cast nz,by exact_mod_cast hz⟩
  · intro h ne lo hi l r
    let i := ((t:ℤ)+h).toNat
    have eq : (i:ℤ) = t+h := Int.toNat_of_nonneg (by omega)
    have bd : i ≤ P.n := by omega
    have lt : gap i t < 2^q :=
      (show gap i t < 2^3 by unfold gap;omega).trans_le (Nat.pow_le_pow_right (by decide) hq)
    obtain ⟨y,ey⟩ := P.off_centre hw hp ht bd (by omega) lt
    have pos : (0:ℤ)<P.term i := by exact_mod_cast P.term_pos i
    have ee : (P.term i:ℤ) = (gap i t:ℤ)*(y:ℤ)^q := by exact_mod_cast ey
    have yn : (y:ℤ) ≠ 0 := by
      intro z;rw [z,zero_pow (by omega),mul_zero] at ee
      omega
    rcases lt_or_gt_of_ne ne with hn|hp
    · refine ⟨-(y:ℤ),neg_ne_zero.mpr yn,?_⟩
      rw [ho.neg_pow,mul_neg,← neg_mul,show -h=(gap i t:ℤ) by unfold gap;omega,←ee]
      exact ⟨pos,P.cast_at eq⟩
    · refine ⟨y,yn,?_⟩
      have d : (gap i t:ℤ)=h := by unfold gap;omega
      rw [d] at ee
      rw [←ee]
      exact ⟨pos,P.cast_at eq⟩

theorem pure_impossible {q t : ℕ} (hw : P.IsPower q) (hp : P.Pattern q t)
    (ht : P.n < t) (hq : 0 < q) (no : NoTriple q) : False := by
  have hn := P.hn
  have root (i : ℕ) (hi : i ≤ P.n) : ∃ y : ℤ, y ≠ 0 ∧ y^q = P.term i := by
    obtain ⟨y,hy⟩ := P.all_pure hw hp ht hi
    have pos := P.term_pos i
    have e : y ≠ 0 := by
      intro bad
      rw [bad,zero_pow hq.ne'] at hy;omega
    exact ⟨y,by exact_mod_cast e,by exact_mod_cast hy.symm⟩
  obtain ⟨x,nx,hx⟩ := root 0 (by omega)
  obtain ⟨y,ny,hy⟩ := root 2 (by omega)
  obtain ⟨z,nz,hz⟩ := root 1 (by omega)
  apply no x y z nx ny nz
  · rw [hx,hy];unfold term;have := P.hd;omega
  · rw [hx,hy,hz];unfold term;push_cast;ring
end AP

namespace Anchored

variable {q n t : ℕ} {B D : ℤ}
theorem reverse (a : Anchored q n t B D) (ho : Odd q) :
    Anchored q n (n-t) B (-D) := by
  have h := a.bound
  refine ⟨a.pos,by omega,?_,?_⟩
  · rw [show indexFac n (n-t) = indexFac n t by unfold indexFac;rw [Nat.sub_sub_self h,mul_comm]]
    exact a.root
  · intro i ne lo hi l r
    obtain ⟨x,nx,pos,eq⟩ := a.along (-i) (by omega) (by omega) (by omega) (by omega) (by omega)
    refine ⟨-x,neg_ne_zero.mpr nx,?_⟩
    rw [ho.neg_pow,mul_neg,←neg_mul,mul_neg,←neg_mul i D]
    exact ⟨pos,eq⟩

/-- The reciprocal arithmetic progressions (2,3,6), (-2,4,1), (-3,3,1). -/
theorem harmonic (a : Anchored q n t B D) (no : NoTriple q) :
    n-t < 6 ∧ (t < 2 ∨ n-t < 4) ∧ (t < 3 ∨ n-t < 3) := by
  have b := a.pos
  have hn := a.bound
  refine ⟨?_,?_,?_⟩
  · by_contra! e
    obtain ⟨x,hx,_,ex⟩ := a.along 2 (by decide) (by decide) (by decide) (by omega) (by omega)
    obtain ⟨y,hy,_,ey⟩ := a.along 6 (by decide) (by decide) (by decide) (by omega) (by omega)
    obtain ⟨z,hz,_,ez⟩ := a.along 3 (by decide) (by decide) (by decide) (by omega) (by omega)
    exact no x y z hx hy hz (by omega) (by omega)
  · by_contra! e
    obtain ⟨x,hx,_,ex⟩ := a.along (-2) (by decide) (by decide) (by decide) (by omega) (by omega)
    obtain ⟨y,hy,_,ey⟩ := a.along 1 (by decide) (by decide) (by decide) (by omega) (by omega)
    obtain ⟨z,hz,_,ez⟩ := a.along 4 (by decide) (by decide) (by decide) (by omega) (by omega)
    exact no x y z hx hy hz (by omega) (by omega)
  · by_contra! e
    obtain ⟨x,hx,_,ex⟩ := a.along (-3) (by decide) (by decide) (by decide) (by omega) (by omega)
    obtain ⟨y,hy,_,ey⟩ := a.along 1 (by decide) (by decide) (by decide) (by omega) (by omega)
    obtain ⟨z,hz,_,ez⟩ := a.along 3 (by decide) (by decide) (by decide) (by omega) (by omega)
    exact no x y z hx hy hz (by omega) (by omega)

theorem orient (a : Anchored q n t B D) (ho : Odd q) :
    ∃ t' : ℕ, ∃ D' : ℤ, 2*t' ≤ n ∧ Anchored q n t' B D' := by
  rcases le_or_gt (2*t) n with h|h
  · exact ⟨t,D,h,a⟩
  · exact ⟨n-t,-D,by omega,a.reverse ho⟩

theorem short (a : Anchored q n t B D) (ho : Odd q) (no : NoTriple q) :
    n ≤ 6 := by
  obtain ⟨t',D',ht,u⟩ := a.orient ho
  have := u.harmonic no
  omega
end Anchored

theorem AP.cubic_general (P : AP) (hw : P.IsPower 3) (hn : 7 ≤ P.n)
    (t : ℕ) (hp : P.Pattern 3 t) : False := by
  rcases le_or_gt t P.n with h|h
  · have := (P.anchored hw hp h (by decide) (by decide)).short (by decide) no_cube_ap
    omega
  · exact P.pure_impossible hw hp h (by decide) no_cube_ap
end Next672
#print axioms Next672.AP.cubic_general
