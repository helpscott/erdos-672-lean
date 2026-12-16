import Next672.Binary
/-! Small boxes of binary equations checked by kernel reduction. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
namespace Next672

def miss (q d N : ℕ) : ℕ → ℕ → Bool
  | 0, a => d*a^q != N
  | h+1, a => let b := a+2^h
              if N < d*b^q then miss q d N h a else miss q d N h b

theorem miss_sound {q d N z : ℕ} (hq : 0<q) (hd : 0<d) (ez : N=d*z^q) :
    ∀ h a, a≤z → z<a+2^h → miss q d N h a = false := by
  intro h
  induction h with
  | zero =>
    intro a h₁ h₂
    have e : z=a := by norm_num at h₂;omega
    simp [miss,ez,e]
  | succ h ih =>
    intro a h₁ h₂
    rw [pow_succ] at h₂
    simp only [miss]
    split
    · next e =>
        have ht : z < a+2^h := by
          by_contra! f
          exact e.not_ge (ez ▸ Nat.mul_le_mul_left d (Nat.pow_le_pow_left f q))
        exact ih a h₁ ht
    · next e =>
        have ht : a+2^h ≤ z := by
          by_contra! f
          apply e
          rw [ez]; exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left f hq.ne') hd
        exact ih _ ht (by omega)

def rowClear (q h x y : ℕ) : Bool :=
  let X := x^q
  let Y := y^q
  let D := X-Y
  miss q 2 (X+Y) h 0 && miss q 2 D h 0 &&
    miss q 1 (4*D) h 0 && miss q 1 (8*D) h 0 && miss q 1 (12*D) h 0 &&
    miss q 1 (24*D) h 0 && miss q 1 (48*D) h 0 && miss q 1 (240*D) h 0

def SmallCheck (q h b : ℕ) :=
  ∀ x : Fin b, ∀ y : Fin x.val, 0<y.val → rowClear q h x.val y.val = true
instance (q h b : ℕ) : Decidable (SmallCheck q h b) := by unfold SmallCheck;infer_instance

lemma avoid {q h N d z : ℕ} (hq : 0<q) (hd : 0<d)
    (hit : miss q d N h 0=true) (cap : N < (2^h)^q) : N≠d*z^q := by
  intro he
  have m : z<2^h := lt_of_not_ge fun b =>
    (Nat.pow_le_pow_left b q).not_gt
      ((Nat.le_mul_of_pos_left _ hd).trans_lt (he ▸ cap))
  have hv := miss_sound hq hd he h 0 (Nat.zero_le _) (by omega)
  rw [hit] at hv
  contradiction

theorem smallCheck_sound {q h b : ℕ} (hq : 0<q)
    (big : 240 * 2^(exponentBound q) ≤ (2^h)^q)
    (xb : 2^(exponentBound q) ≤ b^q) (pass : SmallCheck q h b) : NoBounded q := by
  intro x y z hy hxy lx
  have xlt : x<b := lt_of_not_ge fun e => lx.not_ge (xb.trans (Nat.pow_le_pow_left e _))
  have test := pass ⟨x,xlt⟩ ⟨y,hxy⟩ hy
  change rowClear q h x y = true at test
  simp only [rowClear,Bool.and_eq_true] at test
  obtain ⟨⟨⟨⟨⟨⟨⟨t₁,t₂⟩,t₄⟩,t₈⟩,t₁₂⟩,t₂₄⟩,t₄₈⟩,t₂₄₀⟩ := test
  have ly := Nat.pow_lt_pow_left hxy hq.ne'
  constructor
  · rintro (e|e)
    · exact avoid hq (by decide) t₁ (by omega) e
    · exact avoid (z:=z) hq (by decide) t₂ (by omega) (by omega)
  · intro a ha e
    unfold EqScaled at e
    have ht : a*(x^q-y^q) = 1*z^q := by rw [Nat.mul_sub];omega
    have hm : a*(x^q-y^q) < (2^h)^q := by
      have t : a ≤ 240 := by unfold Coeff at ha;omega
      exact (Nat.mul_le_mul_right _ t).trans_lt (by omega)
    apply avoid hq (by decide) _ hm ht
    rcases ha with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption

end Next672
#print axioms Next672.smallCheck_sound
