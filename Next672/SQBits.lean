import Next672.OctEnd
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
namespace Next672.SQ

def many (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => many f n ||| f n

def mark (j : ℕ) : ℕ := 1 <<< j

def residues (m c : ℕ) : ℕ := many (fun j => mark ((c*j*j)%m)) m

variable {n i m j p c b : ℕ}

lemma mark_yes (j : ℕ) : (mark j).testBit j = true := by
  simp [mark,Nat.testBit_shiftLeft]

lemma many_yes {f : ℕ → ℕ} (hi : i<n) (ok : (f i).testBit j = true) :
    (many f n).testBit j=true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [many,Nat.testBit_or,Bool.or_eq_true]
    by_cases e : i=n
    · right;rwa [←e]
    exact .inl (ih (by omega))

lemma yes_square (hm : 0<m) {z : ℕ} (e : b ≡ c*z^2 [MOD m]) :
    (residues m c).testBit (b%m)=true := by
  apply many_yes (Nat.mod_lt z hm)
  have f : c*(z%m)*(z%m) ≡ b [MOD m] := by
    rw [mul_assoc,←sq]
    exact ((Nat.mod_modEq z m).pow 2 |>.mul_left c).trans e.symm
  rw [show c*(z%m)*(z%m)%m=b%m from f]
  exact mark_yes _

def pairMask (m p i c : ℕ) :=
  many (fun j =>
    let a := j%m
    let d := j/m
    if (a%p=0 ∧ d%p=0) then 0
    else if (residues m c).testBit ((a+i*d)%m) then mark j else 0) (m*m)

def common (m p : ℕ) (C : ℕ → ℕ) : ℕ → ℕ
  | 0 => pairMask m p 0 (C 0)
  | n+1 => common m p C n &&& pairMask m p (n+1) (C (n+1))

lemma common_yes {C : ℕ → ℕ} (h : ∀ i≤n, (pairMask m p i (C i)).testBit j=true) :
    (common m p C n).testBit j=true := by
  induction n with
  | zero => exact h _ (by omega)
  | succ n ih =>
    rw [common,Nat.testBit_and,Bool.and_eq_true]
    exact ⟨ih (fun i hi => h i (by omega)),h _ le_rfl⟩

theorem compatible (P : AP) (C : ℕ → ℕ) (hm : 0<m) (hp : p.Prime) (dv : p ∣ m)
    (h : ∀ i≤P.n, ∃ x : ℕ, P.term i=C i*x^2) : common m p C P.n ≠ 0 := by
  let j := P.a%m + m*(P.d%m)
  have l : j<m*m := by
    have a := Nat.mod_lt P.a hm
    have b := Nat.mod_lt P.d hm
    have e := Nat.mul_le_mul_left m (Nat.succ_le_of_lt b)
    rw [Nat.mul_succ] at e
    unfold j;omega
  have good : (common m p C P.n).testBit j=true := by
    apply common_yes
    intro i hi
    obtain ⟨x,ex⟩ := h i hi
    have e : P.a%m+i*(P.d%m) ≡ C i*x^2 [MOD m] := by
      rw [←ex]
      exact (Nat.mod_modEq _ _).add ((Nat.mod_modEq _ _).mul_left _)
    have g := P.mod_pair hp
    apply many_yes l
    dsimp only [j]
    rw [Nat.add_mul_mod_self_left,Nat.mod_mod,Nat.add_mul_div_left _ _ hm,
      Nat.div_eq_of_lt (Nat.mod_lt _ hm),zero_add,Nat.mod_mod_of_dvd _ dv,Nat.mod_mod_of_dvd _ dv,
      ite_eq_right (by omega),yes_square hm e]
    exact mark_yes _
  intro h
  rw [h,Nat.zero_testBit] at good
  contradiction

end Next672.SQ
#print axioms Next672.SQ.compatible
