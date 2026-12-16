import Next672.CRoot
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 6000
namespace Next672.C150

lemma quartic {T S Q a d : ℚ} (e1 : T^2=2*S+3*a) (e2 : S^2-2*T*Q=3*a^2)
    (e3 : Q^2=a^3-d) :
    ∃ U V : ℚ, U^3-d=V^2 ∧ 4*V^2*a=U*(U^3+8*d) := by
  let U := a+S
  let V := Q-T*S
  have e : V^2=U^3-d := by dsimp [U,V];linear_combination e3+S*e2+S^2*e1
  have v : 2*T*V= -3*U^2 := by dsimp [U,V];linear_combination -e2-2*S*e1
  have u : T^2=a+2*U := by dsimp [U];linarith only [e1]
  refine ⟨U,V,e.symm,?_⟩
  linear_combination (2*T*V-3*U^2)*v-4*V^2*u-8*U*e

lemma half_raw (P : Point) :
    ∃ U V : ℚ, U^3-151875*(P.b:ℚ)^6=V^2 ∧ 4*V^2*P.a=U*(U^3+8*(151875*(P.b:ℚ)^6)) := by
  obtain ⟨i,j,k,a,r,z⟩ := P.root
  let T := 3*i
  let S := (T^2-3*P.a)/2
  apply quartic (T:=T) (S:=S) (Q:=norm3 i j k)
  · dsimp [S];ring
  · have l : S^2-2*T*norm3 i j k=3*(P.a:ℚ)^2-45*(2*i*j+5*k^2)*(2*i*k+3*j^2) := by
      dsimp [S,T,norm3];rw [a];ring
    rw [l,←z,mul_zero,sub_zero]
  · rw [←norm_sq,←a,←r,←z]
    unfold norm3
    ring

namespace Point
def Double (P R : Point) : Prop :=
  4*R.c^2*R.b^2*P.a=P.b^2*R.a*(R.a^3+8*(151875*R.b^6))

theorem exists_half (P : Point) : ∃ R : Point, P.Double R := by
  obtain ⟨U,V,e,g⟩ := half_raw P
  have nb : (P.b:ℚ)≠0 := by exact_mod_cast P.hb.ne'
  have curve : (U/(P.b:ℚ)^2)^3-151875=(V/(P.b:ℚ)^3)^2 := by
    field_simp
    linarith only [e]
  have qp : 4*(V/(P.b:ℚ)^3)^2*((P.a:ℚ)/P.b^2) =
      (U/(P.b:ℚ)^2)*((U/(P.b:ℚ)^2)^3+8*151875) := by
    field_simp
    linarith only [g]
  obtain ⟨R,hr,hs⟩ := rational_point curve
  refine ⟨R,?_⟩
  have nz : (R.b:ℚ)≠0 := by exact_mod_cast R.hb.ne'
  rw [hr,hs] at qp
  field_simp at qp
  have z : 4*(R.c:ℚ)^2*R.b^2*P.a=(P.b:ℚ)^2*R.a*((R.a:ℚ)^3+8*(151875*(R.b:ℚ)^6)) := by
    linarith only [qp]
  unfold Double
  exact_mod_cast z

end Point
end Next672.C150
#print axioms Next672.C150.Point.exists_half
