import Next672.Weak
import OAI.NumberTheory.Beal.SpectralBound.Inequality
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace Next672
open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Cyclic.Fiber
variable {x y T U V q m f : ℕ}

lemma powCover (_h : 0 < x) (hq : m ≤ q) : Cover m (x^q) 1 := by
  intro p
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  by_cases z : x.factorization p.val = 0
  · right; simp [z]
  · left; exact hq.trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero z))

lemma powWeak (h : 0 < x) (hq : f ≤ q) : WeakCover f (x^q) 1 := by
  intro p
  have t := powCover h hq p
  simp only [Nat.factorization_one,Finsupp.zero_apply,nonpos_iff_eq_zero] at t
  exact t.imp_right Or.inl

lemma arch_C {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1/2)
    (ht : 0 < T) (hu : 0 < U) (hv : 0 < V) (u : U ≤ T) (v : V ≤ 2*T) :
    log ((U:ℝ)^s+(V:ℝ)^s) ≤ s*log T+(4/3)*log 2 := by
  have two : (2:ℝ)^s ≤ 3/2 := by
    have t := rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ 2 by norm_num) hs'
    rw [← sqrt_eq_rpow] at t
    exact t.trans (by rw [Real.sqrt_le_iff]; norm_num)
  have hlg : log (5/2) ≤ (4/3)*log 2 := by
    have h := log_le_log (by norm_num : (0:ℝ) < (5/2)^3)
      (by norm_num : (5/2:ℝ)^3 ≤ 2^4)
    rw [log_pow,log_pow] at h
    norm_num at h
    linarith only [h]
  have h : (U:ℝ)^s + (V:ℝ)^s ≤ (5/2)*(T:ℝ)^s := by
    have u' := rpow_le_rpow (by positivity : (0:ℝ) ≤ U) (show (U:ℝ) ≤ T by exact_mod_cast u) hs
    have v' := rpow_le_rpow (by positivity : (0:ℝ) ≤ V) (show (V:ℝ) ≤ 2*T by exact_mod_cast v) hs
    rw [Real.mul_rpow (by norm_num) (by positivity)] at v'
    linarith only [u',v', mul_le_mul_of_nonneg_right two (by positivity : 0 ≤ (T:ℝ)^s)]
  have l := log_le_log (by positivity) h
  rw [log_mul (by norm_num) (by positivity),log_rpow (by positivity)] at l
  linarith only [l,hlg]

def exponentBound (q : ℕ) : ℕ := if q = 5 then 75 else 56

theorem two_powers {X Y : ℤ} (hx : 0 < x) (hy : 0 < y) (hv : 0 < V)
    (hq : q = 5 ∨ 7 ≤ q) (hi : y^q ≤ x^q) (v : V ≤ 2*x^q)
    (cop : (y^q).Coprime V) (absX : X.natAbs = y^q) (absY : Y.natAbs = V)
    (eq : X-Y = (↑(x^q) : ℤ))
    (cost : WeakCover (q-1) V 2) :
    x^q < 2^(exponentBound q) := by
  have glob := global_of_spectral (@Spectral.inequality) localBridge
  have ht : 0 < x^q := by positivity
  have hu : 0 < y^q := by positivity
  by_contra! bad
  have b : (2:ℝ)^(exponentBound q) ≤ ↑(x^q) := by exact_mod_cast bad
  have l := log_le_log (by positivity) b
  rw [log_pow] at l
  have small {i : ℕ} (h : i ≤ q-1) : WeakCover i V 2 := by
    intro p; exact (cost p).imp_left fun m => h.trans m
  rw [exponentBound] at l
  rcases hq with e | e
  · rw [ite_eq_left e] at l
    norm_num only [Nat.cast_ofNat] at l
    have a := arch_C (s:=2 / four.d) (by rw [d_four];norm_num) (by rw [d_four];norm_num)
      ht hu hv hi v
    rw [d_four] at a
    have g := weak_bound (m:=5) (f:=4) (r:=3/4) glob valid_four_672 (by rw [d_four]; norm_num)
      (by decide) (by norm_num) (by rw [d_four]; norm_num) (by norm_num) ht hu hv cop
      (powCover hx (by omega)) (powWeak hy (by omega)) (small (by omega)) absX absY eq
      (by linarith only [l,log_two_gt_d9] : 9 ≤ (2/4)*log ↑(x^q) + (4/3)*log 2)
      (by rw [d_four];exact a)
    rw [Nat.cast_one,Nat.cast_ofNat,log_one] at g
    linarith only [g,l,expense_four,log_two_gt_d9,log_two_lt_d9]
  · rw [ite_eq_right (by omega)] at l
    norm_num only [Nat.cast_ofNat] at l
    have a := arch_C (s:=2 / six.d) (by rw [d_six];norm_num) (by rw [d_six];norm_num)
      ht hu hv hi v
    rw [d_six] at a
    have g := weak_bound (m:=6) (f:=6) (r:=5/6) glob valid_six_672 (by rw [d_six]; norm_num)
      (by decide) (by norm_num) (by rw [d_six]; norm_num) (by norm_num) ht hu hv cop
      (powCover hx (by omega)) (powWeak hy (by omega)) (small (by omega)) absX absY eq
      (by linarith only [l,log_two_gt_d9] : 9 ≤ (2/6)*log ↑(x^q) + (4/3)*log 2)
      (by rw [d_six];exact a)
    rw [Nat.cast_one,Nat.cast_ofNat,log_one] at g
    linarith only [g,l,expense_six,log_two_gt_d9,log_two_lt_d9]

end Next672
#print axioms Next672.two_powers
