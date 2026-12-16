import Next672.Listed
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 12000
namespace Next672
variable {q r m n a d j : ℕ}

def scaleRow (r j i : ℕ) := if j=r then i else 1+i*j
def baseIndex (r j : ℕ) := if j=r then 1 else 0

def Normal (n r m : ℕ) (C : ℕ → ℕ) : Prop :=
  ∃ j : Fin (r+1), ∀ i : Fin (n+1), let w := scaleRow r j i
    w%r=0 ∨ ((C (baseIndex r j))*w)^m%r = (C i)^m%r

instance (n r m : ℕ) (C : ℕ → ℕ) : Decidable (Normal n r m C) := by
  unfold Normal;infer_instance

lemma dir_exists (pr : r.Prime) (cop : a.Coprime d) :
    ∃ j : Fin (r+1), (a + baseIndex r j*d : ℕ)%r ≠ 0 ∧
    ∀ i : ℕ, (a+i*d : ℕ) ≡ (a+baseIndex r j*d)*scaleRow r j i [MOD r] := by
  let _ : Fact r.Prime := ⟨pr⟩
  by_cases s : a%r=0
  · have nd : d%r≠0 := by
      intro g;exact (Nat.Prime.not_coprime_iff_dvd.mpr
        ⟨r,pr,Nat.dvd_of_mod_eq_zero s,Nat.dvd_of_mod_eq_zero g⟩) cop
    refine ⟨⟨r,by omega⟩,?_,?_⟩
    · simpa [baseIndex,Nat.add_mod,s] using nd
    intro i
    simp only [baseIndex,scaleRow,ite_true,one_mul]
    apply (ZMod.natCast_eq_natCast_iff' _ _ _).mp
    push_cast
    rw [(ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mod_eq_zero s)]
    ring
  let y := (d:ZMod r) / (a:ZMod r)
  have h : y.val < r := ZMod.val_lt y
  have ne : (a:ZMod r) ≠ 0 := fun e => s (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp e))
  refine ⟨⟨y.val,by omega⟩,?_,?_⟩
  · simpa [baseIndex,h.ne] using s
  intro i
  simp only [baseIndex,scaleRow,h.ne,ite_false,zero_mul,add_zero]
  apply (ZMod.natCast_eq_natCast_iff' _ _ _).mp
  push_cast
  rw [ZMod.natCast_zmod_val,mul_add,mul_one,mul_left_comm (a:ZMod r) (i:ZMod r),
    show (a:ZMod r)*y=(d:ZMod r) from mul_div_cancel₀ _ ne]

theorem AP.normal (P : AP) (hw : P.IsPower q) (hq : 0<q) (pr : r.Prime)
    (he : q*m=r-1) : Normal P.n r m (basisCoef P.n q P.peak) := by
  obtain ⟨j,nj,mj⟩ := dir_exists pr P.cop
  have hj : baseIndex r j ≤ P.n := by have := P.hn;unfold baseIndex;split <;> omega
  obtain ⟨z,ez⟩ := P.representatives hw hq hj
  have b := (minuscule pr he ez).resolve_left nj
  refine ⟨j,?_⟩
  intro i
  let w := scaleRow r j i
  let t := P.term (baseIndex r j)
  have dm : P.term i ≡ t*w [MOD r] := mj i
  obtain ⟨u,eu⟩ := P.representatives hw hq (show i.val ≤ P.n by omega)
  by_cases div : w%r=0
  · exact .inl div
  have ns : P.term i%r ≠ 0 := by
    intro z
    have dv : r ∣ t*w := Nat.dvd_of_mod_eq_zero (Eq.trans dm.symm z)
    rcases pr.dvd_mul.mp dv with hit|hit
    · exact nj (Nat.mod_eq_zero_of_dvd hit)
    · exact div (Nat.mod_eq_zero_of_dvd hit)
  have c := (minuscule pr he eu).resolve_left ns
  right
  change (basisCoef P.n q P.peak (baseIndex r j)*w)^m%r = _
  have eq := dm.pow m
  unfold Nat.ModEq at eq
  rw [←c,eq,mul_pow,mul_pow]
  exact Nat.ModEq.mul_right _ (show _ ≡ _ [MOD r] from b.symm)
end Next672
#print axioms Next672.AP.normal
