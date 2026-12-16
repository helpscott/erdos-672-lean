import Next672.Euler

/-! Euler's four-term theorem without coprimality, and the two terminal
patterns of the quadratic character argument for Erdős problem 672. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Next672

theorem remove_square {g b : ℕ} (hg : 0 < g) (h : IsSquare (g^2 * b)) : IsSquare b := by
  obtain ⟨r,hr⟩ := (isSquare_iff_exists_sq _).mp h
  obtain ⟨s,rfl⟩ := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
    (show g^2 ∣ r^2 by rw [← hr]; exact dvd_mul_right _ _)
  rw [mul_pow] at hr
  exact (isSquare_iff_exists_sq _).mpr ⟨s,Nat.mul_left_cancel (by positivity) hr⟩

/-- Any four positive terms with positive integer step. -/
theorem euler {a d : ℕ} (ha : 0 < a) (hd : 0 < d) :
    ¬ IsSquare (a * (a+d) * (a+2*d) * (a+3*d)) := by
  intro h
  let g := a.gcd d
  let m := a / g
  let n := d / g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left d ha
  have hm : 0 < m := Nat.div_gcd_pos_of_pos_left d ha
  have hn : 0 < n := Nat.div_gcd_pos_of_pos_right a hd
  have hc : m.Coprime n := Nat.coprime_div_gcd_div_gcd hg
  have e1 : g * m = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a d)
  have e2 : g * n = d := Nat.mul_div_cancel' (Nat.gcd_dvd_right a d)
  have h' : IsSquare ((g^2)^2 * (m * (m+n) * (m+2*n) * (m+3*n))) := by
    rw [show (g^2)^2 * (m * (m+n) * (m+2*n) * (m+3*n)) =
       (g*m) * (g*m+g*n) * (g*m+2*(g*n)) * (g*m+3*(g*n)) by ring,e1,e2]
    exact h
  obtain ⟨x,hx⟩ := (isSquare_iff_exists_sq _).mp (remove_square (by positivity) h')
  exact Erdos672.ap4_prod_ne_sq m n x hm hn hc hx

theorem four_square {a d : ℕ} (ha : 0 < a) (hd : 0 < d) :
    ∀ y : ℕ, (∏ i ∈ Finset.range 4, (a+i*d)) ≠ y^2 := by
  intro y h
  apply euler ha hd
  apply (isSquare_iff_exists_sq _).mpr
  refine ⟨y,?_⟩
  simpa [Finset.prod_range_succ] using h

theorem zero_pattern {a d : ℕ} (ha : 0 < a) (hd : 0 < d)
    (h : ∀ i : ℕ, i < 4 → IsSquare (a+i*d)) : False := by
  apply euler ha hd
  simpa using (((h 0 (by decide)).mul (h 1 (by decide))).mul
    (h 2 (by decide))).mul (h 3 (by decide))

/-- If Bᵢ/i is a rational square, then i*Bᵢ is an integer square.
Only the indices 3,4,6,12 are needed. Both directions of the AP are allowed. -/
theorem endpoint_pattern {a b c d e : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hc : b+a = 2*c) (hd : b+2*a = 3*d) (he : b+3*a = 4*e)
    (h12 : IsSquare (12*b)) (h6 : IsSquare (6*c))
    (h4 : IsSquare (4*d)) (h3 : IsSquare (3*e)) : False := by
  apply euler hb ha
  apply remove_square (by decide : 0 < 6)
  rw [hc, hd, he]
  rw [show 6^2 * (b * (2*c) * (3*d) * (4*e)) =
    12*b * (6*c) * (4*d) * (3*e) by ring]
  exact ((h12.mul h6).mul h4).mul h3

theorem left_pattern {a d : ℕ} (ha : 0 < a)
    (h : ∀ i : ℕ, 1 ≤ i → i ≤ 12 → IsSquare (i*(a+i*d))) : False :=
  endpoint_pattern (a:=a) (b:=a+12*d) (c:=a+6*d) (d:=a+4*d) (e:=a+3*d)
    ha (by omega) (by omega) (by omega) (by omega)
    (h 12 (by decide) (by decide)) (h 6 (by decide) (by decide))
    (h 4 (by decide) (by decide)) (h 3 (by decide) (by decide))

theorem right_pattern {a d n : ℕ} (ha : 0 < a) (hn : 12 ≤ n)
    (h : ∀ i : ℕ, 1 ≤ i → i ≤ 12 → IsSquare (i*(a+(n-i)*d))) : False := by
  apply endpoint_pattern (a:=a+n*d) (b:=a+(n-12)*d) (c:=a+(n-6)*d)
    (d:=a+(n-4)*d) (e:=a+(n-3)*d) (by positivity) (by positivity) ?_ ?_ ?_
    (h 12 (by decide) (by decide)) (h 6 (by decide) (by decide))
    (h 4 (by decide) (by decide)) (h 3 (by decide) (by decide))
  all_goals
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
    simp only [show 12+m-12=m by omega, show 12+m-6=6+m by omega,
      show 12+m-4=8+m by omega, show 12+m-3=9+m by omega]
    ring

end Next672
#print axioms Next672.four_square
#print axioms Next672.left_pattern
#print axioms Next672.right_pattern
