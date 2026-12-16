import Next672.CHalf
import Next672.AnchorEnd
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 6000
namespace Next672.C150

namespace Point
variable {P R : Point} {h D : ℤ}

lemma denominator (d : P.Double R) (s : R.Split h D) : D^2*R.b^2 ∣ P.b^2 := by
  have db : IsCoprime D (R.a^3+8*(151875*R.b^6)) := by
    rw [show R.a^3+8*(151875*R.b^6)=3^2*151875*R.b^6+D*(h^4*D) by
      have e := R.eq
      rw [s.2.1] at e
      linarith only [e]]
    exact ((s.2.2.1.pow_right.mul_right s.dc).mul_right
      s.2.2.2.2.pow_right).add_mul_left_right _
  have bb : IsCoprime R.b (R.a^3+8*(151875*R.b^6)) := by
    rw [show R.a^3+8*(151875*R.b^6)=R.a^3+R.b*(8*151875*R.b^5) by ring]
    exact R.co.symm.pow_right.add_mul_left_right _
  have m : IsCoprime (D^2*R.b^2) (R.a*(R.a^3+8*(151875*R.b^6))) :=
    (s.da.mul_right db).pow_left.mul_left (R.co.symm.mul_right bb).pow_left
  apply m.dvd_of_dvd_mul_right
  unfold Double at d
  rw [←mul_assoc,←d,s.2.1]
  exact ⟨4*h^4*P.a,by ring⟩

lemma decrease (d : P.Double R) : R.a < P.a := by
  obtain ⟨h,D,s⟩ := R.split_point
  have bp := P.hb
  have br := R.hb
  have ap := P.ha
  have ar := R.ha
  have bound := Int.le_of_dvd (by positivity : 0<P.b^2) (denominator d s)
  have lim : 4*R.c^2*R.b^2 ≤ 2500*P.b^2 := by
    rw [s.2.1,show 4*(h^2*D)^2*R.b^2 = (4*h^4)*(D^2*R.b^2) by ring]
    exact mul_le_mul (by linarith only [s.h4]) bound (by positivity) (by norm_num)
  have la : 2500<R.a^3 := by
    have b1 : 1≤R.b^6 := by
      have : 0<R.b^6 := by positivity
      omega
    linarith only [R.eq,b1,sq_nonneg R.c]
  have m : (2500*P.b^2)*R.a < (2500*P.b^2)*P.a := by
    calc
      _ = P.b^2*R.a*2500 := by ring
      _ < P.b^2*R.a*(R.a^3+8*(151875*R.b^6)) := by
        apply mul_lt_mul_of_pos_left _ (by positivity)
        linarith only [la,show 0<151875*R.b^6 by positivity]
      _ = 4*R.c^2*R.b^2*P.a := d.symm
      _ ≤ _ := mul_le_mul_of_nonneg_right lim ap.le
  exact lt_of_mul_lt_mul_left m (by positivity)

theorem empty (P : Point) : False := by
  suffices h : ∀ n : ℕ, ∀ R : Point, R.a.natAbs ≤ n → False from h _ P le_rfl
  intro n
  induction n with
  | zero =>
    intro R m
    have := R.ha
    omega
  | succ n ih =>
    intro R m
    obtain ⟨S,d⟩ := R.exists_half
    exact ih S (by have := decrease d;have := R.ha;have := S.ha;omega)

end Point

theorem no150 : No150 := by
  intro x y z _ _ nz e
  have ne : x+y≠0 := by
    intro h
    rw [show x= -y by omega] at e
    have t : z^3=0 := by linarith only [e]
    exact pow_ne_zero 3 nz t
  have nx : (x:ℚ)+y≠0 := by exact_mod_cast ne
  have eq : (x:ℚ)^3+y^3=150*(z:ℚ)^3 := by exact_mod_cast e
  have p : (450*(z:ℚ)/(x+y))^3-151875=(675*((x:ℚ)-y)/(x+y))^2 := by
    field_simp
    linarith only [eq]
  obtain ⟨P,_,_⟩ := rational_point p
  exact P.empty
end Next672.C150
#print axioms Next672.C150.Point.empty
#print axioms Next672.C150.no150
