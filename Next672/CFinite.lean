import Next672.CResidue
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 6000
namespace Next672.C150

def FourOK (x y z : ℤ) := residue x y z ∨ residue (3*x-15*3*z) (3*y-3*x) (3*z-3*3*y)
instance (x y z : ℤ) : Decidable (FourOK x y z) := by unfold FourOK;infer_instance

lemma four_ok {a r u v w x y z : ℤ} (sh : Shape a r) (q : Rel a r u v w x y z) :
    FourOK x y z := by
  have eq := residue_sq u v w
  rw [←q.1,←q.2.1,←q.2.2] at eq
  have reduce4 {i j : ℤ} (a0 : a ≡ i [ZMOD 4]) (r0 : r ≡ j [ZMOD 4]) :
      residue (i*x-15*j*z) (i*y-j*x) (i*z-3*j*y) :=
    (residue_equiv ((a0.mul_right x).sub ((r0.mul_left 15).mul_right z))
      ((a0.mul_right y).sub (r0.mul_right x))
      ((a0.mul_right z).sub ((r0.mul_left 3).mul_right y))).mp eq
  rcases sh with ⟨ha,hr⟩|⟨ha,hr⟩
  · exact .inl (by simpa using reduce4 (i:=1) (j:=0) ha hr)
  · exact .inr (reduce4 (i:=3) (j:=3) ha hr)

def Few (x y z : ℤ) : Prop :=
  (x=1 ∧ y= -2 ∧ z=3) ∨ (x=1 ∧ y=0 ∧ z=0) ∨
  (x=4 ∧ y= -4 ∧ z=3) ∨ (x=4 ∧ y=0 ∧ z=0) ∨ (x=4 ∧ y=5 ∧ z= -4) ∨
  (x=9 ∧ y=0 ∧ z=0) ∨ (x=1 ∧ y=1 ∧ z= -1) ∨ (x=4 ∧ y=4 ∧ z= -4)
instance (x y z : ℤ) : Decidable (Few x y z) := by unfold Few;infer_instance

def Band (x y z : ℤ) : Prop :=
  -21≤x ∧ x≤21 ∧ -5≤y ∧ y≤5 ∧ -4≤z ∧ z≤4 ∧
    -10≤1000*x+3557*y+4217*z ∧ 1000*x+3557*y+4217*z≤9010

theorem table :
    ∀ i : Fin 43, ∀ j : Fin 11, ∀ k : Fin 9,
    let x := (i.val:ℤ)-21
    let y := (j.val:ℤ)-5
    let z := (k.val:ℤ)-4
    let m := norm3 x y z;
    -10≤1000*x+3557*y+4217*z → 1000*x+3557*y+4217*z≤9010 →
    0<m → FourOK x y z → m.natAbs.sqrt^2=m.natAbs → Few x y z := by
  decide +kernel

lemma finite_cases {x y z m : ℤ} (h : Band x y z) (ok : FourOK x y z)
    (eq : norm3 x y z=m^2) (ne : norm3 x y z≠0) : Few x y z := by
  obtain ⟨xl,xh,yl,yh,zl,zh,lo,hi⟩ := h
  have test := table ⟨(x+21).toNat,by omega⟩ ⟨(y+5).toNat,by omega⟩ ⟨(z+4).toNat,by omega⟩
  dsimp only at test
  rw [show ((x+21).toNat:ℤ)-21=x by omega,show ((y+5).toNat:ℤ)-5=y by omega,
    show ((z+4).toNat:ℤ)-4=z by omega] at test
  apply test lo hi (lt_of_le_of_ne (eq.symm ▸ sq_nonneg m) ne.symm) ok
  rw [eq,Int.natAbs_pow,sq m.natAbs,Nat.sqrt_eq,sq]

def IsSq (x y z : ℤ) : Prop :=
  ∃ a b c : ℤ, x=a^2+30*b*c ∧ y=2*a*b+5*c^2 ∧ z=2*a*c+3*b^2

theorem square_factor {x y z a r u v w m : ℤ} (h : Band x y z) (sh : Shape a r)
    (q : Rel a r u v w x y z) (eq : norm3 x y z=m^2) (ne : norm3 x y z≠0) : IsSq x y z := by
  rcases finite_cases h (four_ok sh q) eq ne with
    ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact ⟨1,-1,0,by decide⟩
  · exact ⟨1,0,0,by decide⟩
  · exact ⟨2,-1,0,by decide⟩
  · exact ⟨2,0,0,by decide⟩
  · exact ⟨2,0,-1,by decide⟩
  · exact ⟨3,0,0,by decide⟩
  · exact (impossible_unit sh q).elim
  · exact (impossible_four sh q).elim
end Next672.C150
#print axioms Next672.C150.table
#print axioms Next672.C150.square_factor
