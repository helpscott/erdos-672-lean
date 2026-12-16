import Next672.Cover
import Next672.Rational

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace Next672
open Real Finset



/-- Removing a factor of at most 2 decreases a valuation by at most one. -/
lemma cover_cut {A B g T : ℕ} (h : Cover 7 A B) (hg : g ∣ 2) (eq : g*T = A)
    (ha : 0 < A) : Cover 6 T B := by
  have gp : 0 < g := Nat.pos_of_dvd_of_pos hg (by decide)
  have tp : 0 < T := Nat.pos_of_mul_pos_left (eq.symm ▸ ha : 0 < g*T)
  intro p
  have e : g.factorization p.val ≤ 1 := by
    have t := (Nat.factorization_le_iff_dvd gp.ne' (by decide : 2 ≠ 0)).mpr hg p.val
    rw [Nat.prime_two.factorization,Finsupp.single_apply] at t
    split at t <;> omega
  have hv := h p
  rw [← eq, Nat.factorization_mul gp.ne' tp.ne',Finsupp.add_apply] at hv
  omega

lemma cover_scale {A B g U : ℕ} (h : Cover 7 A B) (hg : g ∣ 2) (eq : g*U = 2*A)
    (ha : 0 < A) (hb : 0 < B) : Cover 6 U (2*B) := by
  have ce : Cover 7 (2*A) (2*B) := by
    intro p
    have hv := h p
    rw [Nat.factorization_mul (by decide : 2 ≠ 0) ha.ne',
      Nat.factorization_mul (by decide : 2 ≠ 0) hb.ne',Finsupp.add_apply,Finsupp.add_apply]
    omega
  exact cover_cut ce hg eq (by positivity)

namespace AP
variable (P : AP)

lemma adjacent_cop (i : ℕ) : (P.term (i+1)).Coprime (P.term i) := by
  rw [show P.term (i+1) = P.term i + P.d by unfold term; ring]
  exact (Nat.coprime_self_add_right.mpr (P.term_cop i)).symm

/-- Divide a three-term progression by the only possible common factor. -/
lemma triple (i : ℕ) :
    ∃ g T U V : ℕ, g ∣ 2 ∧ g * T = P.term (i+2) ∧
    g * U = 2 * P.term (i+1) ∧ g * V = P.term i ∧
    U.Coprime V ∧ V+T=U ∧ 0 < T ∧ 0 < U ∧ 0 < V := by
  let g := (2 * P.term (i+1)).gcd (P.term i)
  have gp : 0 < g := Nat.gcd_pos_of_pos_right _ (P.term_pos i)
  have hg : g ∣ 2 := by
    unfold g
    rw [(P.adjacent_cop i).gcd_mul_right_cancel]
    exact Nat.gcd_dvd_left _ _
  have id : P.term i + P.term (i+2) = 2*P.term (i+1) := by unfold term; ring
  have hv : g ∣ P.term i := Nat.gcd_dvd_right _ _
  have hu : g ∣ 2*P.term (i+1) := Nat.gcd_dvd_left _ _
  have ht : g ∣ P.term (i+2) := (Nat.dvd_add_right hv).mp (id.symm ▸ hu)
  let T := P.term (i+2) / g
  let U := 2*P.term (i+1) / g
  let V := P.term i / g
  have eT : g * T = P.term (i+2) := Nat.mul_div_cancel' ht
  have eU : g * U = 2*P.term (i+1) := Nat.mul_div_cancel' hu
  have eV : g * V = P.term i := Nat.mul_div_cancel' hv
  refine ⟨g,T,U,V,hg,eT,eU,eV,Nat.coprime_div_gcd_div_gcd gp,?_,?_,?_,?_⟩
  · apply Nat.mul_left_cancel gp
    rw [mul_add,eV,eT,eU,id]
  · exact Nat.div_pos (Nat.le_of_dvd (P.term_pos _) ht) gp
  · exact Nat.div_pos (Nat.le_of_dvd (Nat.mul_pos (by decide) (P.term_pos _)) hu) gp
  · exact Nat.div_pos (Nat.le_of_dvd (P.term_pos _) hv) gp

lemma top_le_T (i : ℕ) {g T : ℕ} (hg : g ∣ 2) (ht : g*T = P.term (i+2)) :
    P.top ≤ P.n * (2*T) := by
  have hn := P.hn
  have e : P.term (i+2) ≤ 2*T := ht ▸ Nat.mul_le_mul_right T (Nat.le_of_dvd (by decide) hg)
  apply le_trans _ (Nat.mul_le_mul_left P.n e)
  unfold top term
  nlinarith [P.ha,P.hd,Nat.zero_le (P.n*(i*P.d)),Nat.zero_le (P.n*P.d)]

lemma triple_bounds {i g T U V : ℕ} (hi : i+2 ≤ P.n) (hg : g ∣ 2)
    (ht : g*T = P.term (i+2)) (hu : g*U = 2 * P.term (i+1))
    (hv : g*V = P.term i) (tp : 0 < T) :
    P.ht - log P.n - log 2 ≤ log T ∧ U ≤ 2 * P.top ∧ V ≤ 2 * P.top := by
  have gp : 0 < g := Nat.pos_of_dvd_of_pos hg (by decide)
  constructor
  · have np := P.n_pos
    have tp' := P.top_pos
    have m : (P.top:ℝ) ≤ P.n * (2*(T:ℝ)) := by exact_mod_cast P.top_le_T i hg ht
    have l := log_le_log (by positivity) m
    rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity)] at l
    unfold AP.ht
    linarith only [l]
  · constructor
    · exact (Nat.le_mul_of_pos_left _ gp).trans (hu.le.trans (Nat.mul_le_mul_left 2 (P.term_le (by omega))))
    · exact (Nat.le_mul_of_pos_left _ gp).trans (hv.le.trans
        ((P.term_le (by omega)).trans (Nat.le_mul_of_pos_left _ (by decide))))

end AP
end Next672
