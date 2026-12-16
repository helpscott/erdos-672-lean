import Next672.Triple
import Next672.Five
/-! Conditional reduction of the exceptional four-term cubic to the
genus-two curve used by Bennett, Bruin, Győry and Hajdu, section 5.2. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
namespace Next672

/-- Only the positive abscissas are needed. Ordinary homogeneous coordinates
encode x=X/W and y=Y/W³ in y²=x⁶−3x³+9. -/
def Sextic : Prop :=
  ∀ X Y W : ℤ, 0 < X → 0 < W →
    Y^2 = X^6-3*X^3*W^3+9*W^6 → X = 2*W

lemma exceptional {r s t u : ℤ} (hr : 0<r) (hs : 0<s) (ht : 0<t) (hu : 0<u)
    (e : 6*r^3 + 4*t^3 = 2*s^3) (f : s^3 + 9*u^3 = 8*t^3)
    (barrier : Sextic) : s^3 = 27*u^3 := by
  have h : 4*r^3=s^3-3*u^3 := by omega
  have x : (4*r*t)^3 = 2*(s^3-3*u^3)*(s^3+9*u^3) := by
    rw [←h,f];ring
  have y : (2*(s^6+27*u^6))^2 =
      (4*r*t)^6 - 3*(4*r*t)^3*(2*s*u)^3 + 9*(2*s*u)^6 := by
    rw [show (4*r*t)^6 = ((4*r*t)^3)^2 by ring,x];ring
  have eq := barrier _ _ _ (by positivity) (by positivity) y
  rw [eq] at x
  have zz : (s^3-27*u^3)*(s^3+u^3)=0 := by linarith only [x]
  exact sub_eq_zero.mp ((mul_eq_zero.mp zz).resolve_right (by positivity))

def order4 (a b i j k l : ℕ) :=
  TwoCol 3 3 a b i=6 ∧ TwoCol 3 3 a b j=1 ∧ TwoCol 3 3 a b k=4 ∧ TwoCol 3 3 a b l=9
instance (a b i j k l : ℕ) : Decidable (order4 a b i j k l) := by unfold order4;infer_instance

lemma check_four : ∀ a b : Fin 5, (∃ x y : Fin 7, AtPair 3 3 7 2 a b x y) →
    (∃ t : Fin 5, MatchTwo 3 3 a b t) ∨ order4 a b 0 1 2 3 ∨ order4 a b 3 2 1 0 :=
  by decide +kernel

namespace AP
variable (P : AP)

lemma exc_order (hn : P.n=3) (hw : P.IsPower 3)
    {i j k l : ℕ} (hi : i ≤ 3) (hj : j ≤ 3) (hk : k ≤ 3) (hl : l ≤ 3)
    (e : P.term i + P.term k = 2*P.term j) (f : P.term j + P.term l = 2*P.term k)
    (cop : (P.term j).Coprime (P.term k))
    (o : order4 (P.peak 2) (P.peak 3) i j k l) (barrier : Sextic) : False := by
  have obtainRoot (p : ℕ) (hp : p ≤ 3) :
      ∃ z : ℕ, 0 < z ∧ P.term p = TwoCol 3 3 (P.peak 2) (P.peak 3) p * z^3 := by
    obtain ⟨z,eq⟩ := P.representatives hw (by decide) (show p ≤ P.n by omega)
    rw [P.two_basis (by omega),hn] at eq
    have pos := P.term_pos p
    exact ⟨z,by by_contra! dz;rw [Nat.eq_zero_of_le_zero dz] at eq;norm_num at eq;omega,eq⟩
  obtain ⟨r,hr,rr⟩ := obtainRoot i hi
  obtain ⟨s,hs,ss⟩ := obtainRoot j hj
  obtain ⟨t,ht,tt⟩ := obtainRoot k hk
  obtain ⟨u,hu,uu⟩ := obtainRoot l hl
  obtain ⟨a,b,c,d⟩ := o
  rw [a] at rr
  rw [b,one_mul] at ss
  rw [c] at tt
  rw [d] at uu
  rw [rr,tt,ss] at e
  rw [ss,uu,tt,←mul_assoc] at f
  have eq : s^3 = 27*u^3 := by
    have z := exceptional (r:=r) (s:=s) (t:=t) (u:=u)
      (by exact_mod_cast hr) (by exact_mod_cast hs) (by exact_mod_cast ht) (by exact_mod_cast hu)
      (by exact_mod_cast e) (by exact_mod_cast (show s^3 + 9*u^3 = 8*t^3 from f)) barrier
    exact_mod_cast z
  apply Nat.Prime.not_coprime_iff_dvd.mpr _ cop
  exact ⟨3,Nat.prime_three,by rw [ss,eq];omega,by rw [tt];omega⟩

theorem four_cubic (hn : P.n=3) (hw : P.IsPower 3) (barrier : Sextic) : False := by
  have le : P.n ≤ 4 := by omega
  have e := P.two_necessary le hw (by decide) (by decide : Nat.Prime 7) (by decide : 3*2=7-1)
  rw [hn] at e
  have u : P.peak 2 < 5 := by have := P.peak_le 2;omega
  have v : P.peak 3 < 5 := by have := P.peak_le 3;omega
  rcases check_four ⟨_,u⟩ ⟨_,v⟩ e with ⟨t,m⟩|o|o
  · apply P.cubic_pattern (t:=t) hw
    · apply P.from_match le;rw [hn];exact m
    · intro h;omega
  · exact P.exc_order hn hw (i:=0) (j:=1) (k:=2) (l:=3)
      (by decide) (by decide) (by decide) (by decide) (by unfold term;omega)
      (by unfold term;omega) (P.adjacent_cop 1).symm o barrier
  · exact P.exc_order hn hw (i:=3) (j:=2) (k:=1) (l:=0)
      (by decide) (by decide) (by decide) (by decide) (by unfold term;omega)
      (by unfold term;omega) (P.adjacent_cop 1) o barrier
end AP

theorem four_of_sextic (barrier : Sextic) : Step672.NoPower 4 3 := by
  intro a d ha hd hc y h
  let P : AP := ⟨a,d,3,ha,hd,by decide,hc⟩
  exact P.four_cubic rfl ⟨y,h⟩ barrier
end Next672
#print axioms Next672.four_of_sextic
