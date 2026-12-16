import Next672.MediumPrime
import Next672.MediumCert
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Next672
open Real Finset
namespace AP
variable (P : AP)

lemma rank_medium {q : ℕ} (hw : P.IsPower q) (hq : needed P.n ≤ q) (hn : P.n ≤ 33) :
    (needed P.n:ℝ)*log (floorPrime P.n) ≤ P.ht ∧ 27 ≤ P.ht-log P.n-log 2 := by
  obtain ⟨hm,hz,hz',hc,_⟩ := cert P.n P.hn hn
  have np := P.hn
  have qp : 0 < q := by omega
  have hb := P.big_medium hw (by omega) hn
  have l : (needed P.n:ℝ)*log P.n < P.ht :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by exact_mod_cast hq) (log_natCast_nonneg P.n))
      (P.ht_gt hw hb qp)
  have count : (Nat.primesLE (floorPrime P.n-1)).card < P.base.card := by
    rw [primes_eq _ (by omega)]
    by_contra! b
    have u := (Nat.mul_le_mul_left (needed P.n) b).trans hc
    have v : (needed P.n:ℝ)*P.base.card ≤ (↑(needed P.n-1):ℝ)*P.n := by exact_mod_cast u
    rw [Nat.cast_sub (by omega),Nat.cast_one] at v
    have u₁ := mul_le_mul_of_nonneg_right v P.ht_pos.le
    have u₂ := mul_lt_mul_of_pos_left l (show (0:ℝ)<P.n by exact_mod_cast P.n_pos)
    have u₃ := mul_le_mul_of_nonneg_left P.card_lower (Nat.cast_nonneg (α:=ℝ) (needed P.n))
    linarith only [u₁,u₂,u₃]
  have main : (needed P.n:ℝ)*log (floorPrime P.n) ≤ P.ht :=
    le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hq) (log_natCast_nonneg _))
      (P.rank_ht hw hb qp (by omega) count)
  refine ⟨main,?_⟩
  have l1 := log_le_log (by positivity : (0:ℝ)<P.n)
    (show (P.n:ℝ) ≤ floorPrime P.n by exact_mod_cast hz.le)
  have l2 := log_le_log (by norm_num : (0:ℝ)<2^2)
    (show (2:ℝ)^2 ≤ floorPrime P.n by exact_mod_cast (show 2^2 ≤ floorPrime P.n by omega))
  rw [log_pow] at l2
  norm_num at l2
  have h23 := mul_le_mul_of_nonneg_right (show (23:ℝ) ≤ needed P.n by exact_mod_cast hm)
    (log_natCast_nonneg (floorPrime P.n))
  linarith only [main,h23,l1,l2,log_two_gt_d9]

def toll (i : ℕ) := P.smallPart i * (if P.idx 2 = i then 2^(bump P.n) else 1)
lemma toll_pos (i : ℕ) : 0 < P.toll i := by
  unfold toll
  have := P.small_pos i
  split <;> positivity

lemma cover_toll {q : ℕ} (hw : P.IsPower q) (hq : 23 ≤ q)
    (hn : P.n ≤ 33) {i : ℕ} (hi : i ≤ P.n) : Cover 7 (P.term i) (P.toll i) := by
  intro p
  have up : (P.smallPart i).factorization p.val ≤ (P.toll i).factorization p.val :=
    (Nat.factorization_le_iff_dvd (P.small_pos _).ne' (P.toll_pos _).ne').mpr
      (dvd_mul_right _ _) p.val
  by_cases hd : p.val ∣ P.term i
  · have hp := P.term_in_total p.property hi hd
    by_cases hj : P.idx p.val = i
    · by_cases he : 7 ≤ (P.term i).factorization p.val
      · exact .inl he
      have lt : P.e p.val < 7 := by unfold e; rw [hj]; omega
      have p2 : p.val = 2 := by
        have e := p.property.two_le
        by_contra h
        have := P.leader_odd hw hq hn hp (by omega)
        omega
      rw [p2] at hj hp lt
      have big : ¬P.n ≤ 17 := by
        intro h
        have h₁ := P.delete_bound hp
        have h₂ := P.vf_lower hw hp
        have h₃ := P.vf_low_n h
        omega
      right
      rw [toll,ite_eq_left hj, bump, ite_eq_right big, Nat.factorization_mul (P.small_pos _).ne'
        (by decide),Finsupp.add_apply,p2,Nat.prime_two.factorization_pow,Finsupp.single_eq_same]
      rw [p2] at he
      omega
    · right; exact le_trans (by rw [P.small_fac hp,extra, ite_eq_right hj]) up
  · right; rw [Nat.factorization_eq_zero_of_not_dvd hd]; exact Nat.zero_le _

def bill (i : ℕ) : ℝ := log (P.toll i)
lemma bill_nn (i : ℕ) : 0 ≤ P.bill i := log_natCast_nonneg _

lemma bill_total : ∑ i ∈ range (P.n+1), P.bill i ≤
      (bump P.n:ℝ)*log 2 + log (P.n.factorial:ℝ) := by
  have sub : ∏ i ∈ range (P.n+1), P.toll i ≤ P.n.factorial * 2^(bump P.n) := by
    unfold toll
    have hh : P.idx 2 ∈ range (P.n+1) := by simpa using P.idx_le 2
    rw [prod_mul_distrib]
    simp only [prod_ite_eq,ite_eq_left hh]
    exact Nat.mul_le_mul_right _ (Nat.le_of_dvd (Nat.factorial_pos _) P.part_prod_dvd)
  have r : (∏ i ∈ range (P.n+1), (P.toll i:ℝ)) ≤ (P.n.factorial:ℝ)*2^(bump P.n) := by
    exact_mod_cast sub
  have hp (i : ℕ) (_ : i ∈ range (P.n+1)) : 0 < (P.toll i:ℝ) := by exact_mod_cast P.toll_pos i
  have f := Nat.factorial_pos P.n
  have lg := log_le_log (prod_pos hp) r
  rw [log_prod (fun i hi => (hp i hi).ne'),log_mul (by positivity) (by positivity),log_pow,add_comm (log (P.n.factorial:ℝ))] at lg
  exact lg

end AP
end Next672
#print axioms Next672.AP.rank_medium
#print axioms Next672.AP.cover_toll
#print axioms Next672.AP.bill_total
