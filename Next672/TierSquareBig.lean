import Step672.LargePrime
import Next672.Short
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
namespace Next672
namespace AP

lemma square_margin {n j : ℕ} (hn : 74≤n) (hu : n≤109) (hj : j≤34) :
    n^n*(n*2^n)*j.lcmUpto^2 < (max (3*n) (j^2))^n := by
  have check : ∀ i : Fin 110, 74 ≤ i.val → ∀ k : Fin 35,
      i.val^i.val*(i.val*2^i.val)*k.val.lcmUpto^2 < (max (3*i.val) (k.val^2))^i.val :=
    by decide +kernel
  exact check ⟨n,by omega⟩ hn ⟨j,by omega⟩

theorem bigger_square (P : AP) (hw : P.IsPower 2) (hn : 74≤P.n) (hu : P.n≤109) :
    P.BigFactor := by
  by_contra hb
  let A : Step672.AP := ⟨P.a,P.d,P.n,P.ha,P.hd,by omega,P.cop⟩
  have w : A.IsPower 2 := hw
  have f : ¬ A.BigFactor := hb
  have lo : 74≤A.n := hn
  have hi : A.n≤109 := hu
  have us : A.top.sqrt≤34 := by
    have sm := A.top_small f
    have u := sm.trans (Nat.pow_le_pow_left hi 3)
    by_contra! neg
    have lt := (Nat.pow_le_pow_left (show 35≤A.top.sqrt by omega) 2).trans
      (show A.top.sqrt^2 ≤ A.top by rw [sq];exact Nat.sqrt_le _)
    have := Nat.pow_le_pow_left lt 2
    omega
  have tp := A.n_pos
  have t : A.n.factorial*(max (3*A.n) (A.top.sqrt^2))^A.n ≤ A.n^A.n*A.total := by
    rcases le_total (3*A.n) (A.top.sqrt^2) with l|l
    · rw [max_eq_right l]
      have d : A.top.sqrt^2 ≤ A.top := by rw [sq];exact Nat.sqrt_le _
      exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left d _)).trans A.elementary_product
    · rw [max_eq_left l,mul_pow]
      have m := Nat.mul_le_mul_left (A.n^A.n) (A.square_min_total w f)
      exact (by convert m using 1; ring)
  have up := t.trans (Nat.mul_le_mul_left _ (A.parity_bound w))
  have g := Nat.mul_lt_mul_of_pos_left (square_margin lo hi us) (Nat.factorial_pos A.n)
  apply g.not_ge
  convert up using 1
  ring
end AP
end Next672
#print axioms Next672.AP.bigger_square
