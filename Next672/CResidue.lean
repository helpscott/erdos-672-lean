import Next672.CNorm
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 6000
namespace Next672.C150

def residue (x y z : ℤ) : Prop :=
  let a := x%4
  let b := y%4
  let c := z%4
  (a=0 ∧ b=0 ∧ (c=0 ∨ c=3)) ∨ (a=0 ∧ b=1 ∧ c=0) ∨
    (a=1 ∧ b=0 ∧ c=0) ∨ (a=1 ∧ b=1 ∧ c=2) ∨ (a=1 ∧ b=2 ∧ c=3) ∨
    (a=2 ∧ b=1 ∧ c=3) ∨ (a=3 ∧ b=3 ∧ c=1)
instance (x y z : ℤ) : Decidable (residue x y z) := by unfold residue;dsimp only;infer_instance

lemma reduce {n : ℕ} (hn : 0<n) (x : ℤ) :
    ∃ i : Fin n, (i.val:ℤ) ≡ x [ZMOD n] := by
  have l := Int.emod_lt_of_pos x (show 0<(n:ℤ) by exact_mod_cast hn)
  have h := Int.emod_nonneg x (show (n:ℤ)≠0 by exact_mod_cast hn.ne')
  refine ⟨⟨(x%n).toNat,by omega⟩,?_⟩
  change ((x%n).toNat:ℤ) ≡ x [ZMOD n]
  rw [Int.toNat_of_nonneg h]
  exact Int.mod_modEq x n

lemma residue_equiv {a b c x y z : ℤ} (ea : a ≡ x [ZMOD 4]) (eb : b ≡ y [ZMOD 4])
    (ec : c ≡ z [ZMOD 4]) : residue a b c ↔ residue x y z := by
  unfold residue
  unfold Int.ModEq at *
  rw [ea,eb,ec]

lemma residue_sq (u v w : ℤ) :
    residue (u^2+30*v*w) (2*u*v+5*w^2) (2*u*w+3*v^2) := by
  have tab : ∀ i j k : Fin 4, let x:ℤ:=i;let y:ℤ:=j;let z:ℤ:=k
      residue (x^2+30*y*z) (2*x*y+5*z^2) (2*x*z+3*y^2) := by decide +kernel
  obtain ⟨i,a⟩ := reduce (by decide : 0<4) u
  obtain ⟨j,b⟩ := reduce (by decide : 0<4) v
  obtain ⟨k,c⟩ := reduce (by decide : 0<4) w
  exact (residue_equiv ((a.pow 2).add ((b.mul_left 30).mul c))
    (((a.mul_left 2).mul b).add ((c.pow 2).mul_left 5))
    (((a.mul_left 2).mul c).add ((b.pow 2).mul_left 3))).mp (tab i j k)

def Shape (a r : ℤ) : Prop := (a%4=1 ∧ r%4=0) ∨ (a%4=3 ∧ r%4=3)

lemma shape {a b c : ℤ} (cop : IsCoprime a b) (eq : a^3-151875*b^6 = c^2) :
    Shape a (15*b^2) := by
  have tab : ∀ i j k : Fin 8, let x:ℤ:=i;let y:ℤ:=j;let z:ℤ:=k
      (x%2≠0 ∨ y%2≠0) → (x^3-151875*y^6)%8=z^2%8 →
      ((x%4=1 ∧ 15*y^2%4=0) ∨ (x%4=3 ∧ 15*y^2%4=3)) := by decide +kernel
  obtain ⟨i,di⟩ := reduce (by decide : 0<8) a
  obtain ⟨j,dj⟩ := reduce (by decide : 0<8) b
  obtain ⟨k,dk⟩ := reduce (by decide : 0<8) c
  have xy : (i.val:ℤ)%2≠0 ∨ (j.val:ℤ)%2≠0 := by
    by_contra! h
    unfold Int.ModEq at di dj
    norm_num at di dj
    exact Int.prime_two.not_isUnit (cop.isUnit_of_dvd' (by omega : 2 ∣ a) (by omega))
  have m := ((di.pow 3).sub ((dj.pow 6).mul_left 151875))
  rw [eq] at m
  have t := tab i j k xy (m.trans (dk.pow 2).symm)
  have q := (dj.pow 2).mul_left 15
  unfold Int.ModEq at q di
  norm_num at q di
  unfold Shape
  omega

lemma even_coords {u v w : ℤ} (h1 : 2 ∣ u^2+30*v*w)
    (h2 : 2 ∣ 2*u*v+5*w^2) (h3 : 2 ∣ 2*u*w+3*v^2) :
    2 ∣ u ∧ 2 ∣ v ∧ 2 ∣ w := by
  rw [mul_assoc] at h1
  rw [mul_assoc] at h2 h3
  exact ⟨Int.prime_two.dvd_of_dvd_pow (by omega : 2 ∣ u^2),
    Int.prime_two.dvd_of_dvd_pow (by omega : 2 ∣ v^2),
    Int.prime_two.dvd_of_dvd_pow (by omega : 2 ∣ w^2)⟩

lemma impossible_unit {a r u v w : ℤ} (sh : Shape a r) (e : Rel a r u v w 1 1 (-1)) : False := by
  obtain ⟨x,y,z⟩ := e
  have rs := residue_sq u v w
  rw [←x,←y,←z] at rs
  ring_nf at x y z rs
  have fr : a%4=3 ∧ r%4=3 := by
    unfold Shape at sh
    unfold residue at rs
    omega
  obtain ⟨⟨i,rfl⟩,⟨j,rfl⟩,⟨k,rfl⟩⟩ :=
    even_coords (u:=u) (v:=v) (w:=w) (by convert (show 2 ∣ a+15*r by omega) using 1;linarith)
      (by convert (show 2 ∣ a-r by omega) using 1;linarith)
      (by convert (show 2 ∣ -a-3*r by omega) using 1;linarith)
  have g : a+15*r=4*(i^2+30*j*k) := by linarith only [x]
  have h : a-r=4*(2*i*j+5*k^2) := by linarith only [y]
  have l : -a-3*r=4*(2*i*k+3*j^2) := by linarith only [z]
  have s := residue_sq i j k
  unfold residue at s
  omega

lemma impossible_four {a r u v w : ℤ} (sh : Shape a r) (e : Rel a r u v w 4 4 (-4)) : False := by
  obtain ⟨x,y,z⟩ := e
  obtain ⟨⟨i,rfl⟩,⟨j,rfl⟩,⟨k,rfl⟩⟩ :=
    even_coords (u:=u) (v:=v) (w:=w) (by rw [←x];omega) (by rw [←y];omega) (by rw [←z];omega)
  apply impossible_unit (u:=i) (v:=j) (w:=k) sh
  exact ⟨by linarith only [x],by linarith only [y],by linarith only [z]⟩
end Next672.C150
#print axioms Next672.C150.impossible_four
