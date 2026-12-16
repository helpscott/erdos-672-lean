import Next672.KRational
import Next672.FourCube
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 10000
namespace Next672.K6
open NumberField Module
open scoped NumberField nonZeroDivisors

lemma table9 : ∀ s t r u : ZMod 9, 3*s^3≠0 → 4*r^3=s^3-3*u^3 →
    s^3+9*u^3=8*t^3 → 3*(2*s*u)≠0 ∧ 3*(4*r*t-2*(2*s*u))=0 := by decide +kernel

lemma mod9 {n : ℤ} : 3*(n:ZMod 9)=0 ↔ 3∣n := by
  rw [show (3:ZMod 9)*n=((3*n:ℤ):ZMod 9) by push_cast;rfl,ZMod.intCast_zmod_eq_zero_iff_dvd]
  norm_num
  omega

lemma residues {r s t u : ℤ} (hs : ¬3∣s^3) (h : 4*r^3=s^3-3*u^3)
    (f : s^3 + 9*u^3 = 8*t^3) : ¬3∣2*s*u ∧ 3∣4*r*t-2*(2*s*u) := by
  rw [←mod9,←mod9]
  rw [←mod9] at hs
  push_cast at hs ⊢
  exact table9 _ _ _ _ hs (by simpa using congrArg (fun z:ℤ => (z:ZMod 9)) h)
    (by simpa using congrArg (fun z:ℤ => (z:ZMod 9)) f)

end Next672.K6

namespace Next672
lemma exceptional_prime {r s t u : ℤ} (_hr : 0<r) (hs : 0<s) (_ht : 0<t) (hu : 0<u)
    (e : 6*r^3 + 4*t^3 = 2*s^3) (f : s^3 + 9*u^3 = 8*t^3)
    (nz : ¬3∣s^3) : s^3 = 27*u^3 := by
  have h : 4*r^3=s^3-3*u^3 := by omega
  have x : (4*r*t)^3 = 2*(s^3-3*u^3)*(s^3+9*u^3) := by
    rw [←h,f];ring
  have y : (2*(s^6+27*u^6))^2 =
      (4*r*t)^6 - 3*(4*r*t)^3*(2*s*u)^3 + 9*(2*s*u)^6 := by
    rw [show (4*r*t)^6 = ((4*r*t)^3)^2 by ring,x];ring
  obtain ⟨w,d⟩ := K6.residues nz h f
  have eq := K6.rational_sextic w d y
  rw [eq] at x
  have zz : (s^3-27*u^3)*(s^3+u^3)=0 := by linarith only [x]
  exact sub_eq_zero.mp ((mul_eq_zero.mp zz).resolve_right (by positivity))


namespace AP
variable (P : AP)

lemma exc_prime (hn : P.n=3) (hw : P.IsPower 3)
    {i j k l : ℕ} (hi : i ≤ 3) (hj : j ≤ 3) (hk : k ≤ 3) (hl : l ≤ 3)
    (e : P.term i + P.term k = 2*P.term j) (f : P.term j + P.term l = 2*P.term k)
    (cop : (P.term j).Coprime (P.term k))
    (o : order4 (P.peak 2) (P.peak 3) i j k l) : False := by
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
    have ns : ¬3∣s^3 := by
      intro v
      apply Nat.Prime.not_coprime_iff_dvd.mpr _ cop
      exact ⟨3,Nat.prime_three,by rw [ss];exact v,by rw [tt];omega⟩
    have z := exceptional_prime (r:=r) (s:=s) (t:=t) (u:=u)
      (by exact_mod_cast hr) (by exact_mod_cast hs) (by exact_mod_cast ht) (by exact_mod_cast hu)
      (by exact_mod_cast e) (by exact_mod_cast (show s^3 + 9*u^3 = 8*t^3 from f))
      (by exact_mod_cast ns)
    exact_mod_cast z
  apply Nat.Prime.not_coprime_iff_dvd.mpr _ cop
  exact ⟨3,Nat.prime_three,by rw [ss,eq];omega,by rw [tt];omega⟩

theorem four_proved (hn : P.n=3) (hw : P.IsPower 3) : False := by
  have le : P.n ≤ 4 := by omega
  have e := P.two_necessary le hw (by decide) (by decide : Nat.Prime 7) (by decide : 3*2=7-1)
  rw [hn] at e
  have u : P.peak 2 < 5 := by have := P.peak_le 2;omega
  have v : P.peak 3 < 5 := by have := P.peak_le 3;omega
  rcases check_four ⟨_,u⟩ ⟨_,v⟩ e with ⟨t,m⟩|o|o
  · apply P.cubic_pattern (t:=t) hw
    · apply P.from_match le;rw [hn];exact m
    · intro h;omega
  · exact P.exc_prime hn hw (i:=0) (j:=1) (k:=2) (l:=3)
      (by decide) (by decide) (by decide) (by decide) (by unfold term;omega)
      (by unfold term;omega) (P.adjacent_cop 1).symm o
  · exact P.exc_prime hn hw (i:=3) (j:=2) (k:=1) (l:=0)
      (by decide) (by decide) (by decide) (by decide) (by unfold term;omega)
      (by unfold term;omega) (P.adjacent_cop 1) o
end AP

theorem four_cube : Step672.NoPower 4 3 := by
  intro a d ha hd hc y h
  let P : AP := ⟨a,d,3,ha,hd,by decide,hc⟩
  exact P.four_proved rfl ⟨y,h⟩
end Next672

#print axioms Next672.four_cube
