import Next672.KMap
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 10000
namespace Next672.K6
open NumberField Module
open scoped NumberField nonZeroDivisors

lemma rz (n : ℤ) : R3.Reg (n:M) := by
  simpa only [map_intCast] using R3.reg n

lemma cast_g {n : ℤ} (d : 3∣n) : R3.G (n:M) 4 := by
  obtain ⟨a,rfl⟩ := d
  push_cast
  exact (v3.g.mul_reg (rz a)).mono (by decide)

lemma cast_sq {n : ℤ} (d : ¬3∣n) : R3.Cong 4 ((n:M)^2) 1 := by
  have p : 3∣n^2-1 := by
    have f : 3∣n-1 ∨ 3∣n+1 := by omega
    rw [show n^2-1=(n-1)*(n+1) by ring]
    rcases f with s|s
    · exact dvd_mul_of_dvd_left s _
    · exact dvd_mul_of_dvd_right s _
  simpa [Place.Cong] using cast_g p

lemma extract (a : ℤ) (h : a≠0) : ∃ k : ℤ, 0≤k ∧ ∃ z : ℤ, ¬3∣z ∧ (a:M)=(z:M)*θ^k := by
  suffices aux : ∀ n : ℕ, ∀ b : ℤ, b.natAbs≤n → b≠0 →
      ∃ k : ℤ, 0≤k ∧ ∃ z : ℤ, ¬3∣z ∧ (b:M)=(z:M)*θ^k from aux a.natAbs a le_rfl h
  intro n
  induction n with
  | zero => intro b l v;omega
  | succ n ih =>
    intro b l v
    by_cases d : 3∣b
    · obtain ⟨c,rfl⟩ := d
      obtain ⟨k,hk,z,hz,p⟩ := ih c (by omega) (by omega)
      refine ⟨k+3,by omega,z,hz,?_⟩
      rw [Int.cast_mul,p,zpow_add₀ θne,show θ^(3:ℤ)=3 by norm_num;exact θ3]
      push_cast
      ring
    · exact ⟨0,le_rfl,b,d,by simp⟩

theorem rational_sextic {X W Y : ℤ} (w : ¬3∣W) (p : 3∣X-2*W)
    (e : Y^2=X^6-3*X^3*W^3+9*W^6) : X=2*W := by
  by_contra a
  obtain ⟨k,hk,z,hz,j⟩ := extract (X-2*W) (sub_ne_zero.mpr a)
  have s := cast_sq w
  have t := sq_unit (s.unit R3.u1 (by decide))
  have n := t.ne
  have g : (X:M)/W-2=((X-2*W:ℤ):M)/W := by push_cast;field_simp
  have c : R3.Cong 4 ((X:M)/W) 2 := by rw [Place.Cong,g];exact (cast_g p).div_u t
  have l : (X:M)/W-2=(z/W:M)*θ^k := by rw [g,j];ring
  have u : R3.Cong 4 ((z/W:M)^2) 1 := by
    rw [div_pow,div_eq_mul_inv]
    have r := s.inv (t.pow 2) R3.u1
    rw [inv_one] at r
    exact (cast_sq hz).mul_one r (by decide)
  apply sextic_gap c (by simp) (y:=(Y:M)/W^3) (by simp) _ hk l u
  field_simp
  exact_mod_cast (show Y^2=X^3*(X^3-W^3*3)+W^6*9 by rw [e];ring)

end Next672.K6
#print axioms Next672.K6.rational_sextic
