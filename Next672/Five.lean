import Next672.Representatives
import Next672.AnchorEnd
import Step672.Statement
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 8000
namespace Next672
open Finset
def TwoCol (n q a b i : ℕ) :=
  2^(column n q 2 a i).val*3^(column n q 3 b i).val
def AtPair (n q r m a b x y : ℕ) : Prop :=
  (x≠0 ∨ y≠0) ∧ ∀ i : Fin (n+1), (x+i.val*y)%r=0 ∨
    (x+i.val*y)^m%r=(TwoCol n q a b i.val)^m%r
instance (n q r m a b x y : ℕ) : Decidable (AtPair n q r m a b x y) := by
  unfold AtPair;infer_instance
def MatchTwo (n q a b t : ℕ) : Prop :=
  (∀ i : Fin (n+1), column n q 2 a i.val=column n q 2 t i.val) ∧
  (∀ i : Fin (n+1), column n q 3 b i.val=column n q 3 t i.val)
instance (n q a b t : ℕ) : Decidable (MatchTwo n q a b t) := by
  unfold MatchTwo;infer_instance
theorem check_five : ∀ a b : Fin 6, (∃ x y : Fin 7, AtPair 4 3 7 2 a b x y) →
    ∃ t : Fin 6, MatchTwo 4 3 a b t := by decide +kernel

theorem check_square_five : ∀ a b : Fin 6, (∃ x y : Fin 3, AtPair 4 2 3 1 a b x y) →
    TwoCol 4 2 a b 0=1 ∨ TwoCol 4 2 a b 4=1 := by decide +kernel

namespace AP
variable (P : AP)
lemma two_basis (hn : P.n ≤ 4) (q i : ℕ) :
    basisCoef P.n q P.peak i = TwoCol P.n q (P.peak 2) (P.peak 3) i := by
  have t : (range (P.n+1)).filter Nat.Prime = {2,3} := by
    have := P.hn
    rcases show P.n=3 ∨ P.n=4 by omega with e|e <;> rw [e] <;> decide
  rw [basisCoef,t,prod_insert (by decide : (2:ℕ) ∉ ({3}:Finset ℕ)),prod_singleton,TwoCol]

lemma two_necessary {q r m : ℕ} (hn : P.n ≤ 4) (hw : P.IsPower q) (hq : 0<q) (pr : r.Prime)
    (he : q*m=r-1) : ∃ x y : Fin r, AtPair P.n q r m (P.peak 2) (P.peak 3) x y := by
  refine ⟨⟨_,Nat.mod_lt P.a pr.pos⟩,⟨_,Nat.mod_lt P.d pr.pos⟩,P.mod_pair pr,?_⟩
  intro i
  have e := P.test_residue hw hq pr he (show i.val ≤ P.n by omega)
  rwa [P.two_basis hn] at e

lemma from_match {q t : ℕ} (hn : P.n ≤ 4)
    (h : MatchTwo P.n q (P.peak 2) (P.peak 3) t) : P.Pattern q t := by
  intro p pr hp i hi
  have pl := pr.two_le
  have p4 : p ≠ 4 := by intro e; subst p;revert pr;decide
  rcases show p=2 ∨ p=3 by omega with rfl|rfl
  · exact h.1 ⟨i,by omega⟩
  · exact h.2 ⟨i,by omega⟩

lemma five_cube (hn : P.n=4) (hw : P.IsPower 3) : False := by
  have e := P.two_necessary hn.le hw (by decide) (by decide : Nat.Prime 7) (by decide : 3*2=7-1)
  rw [hn] at e
  have u : P.peak 2 < 6 := by have := P.peak_le 2;omega
  have v : P.peak 3 < 6 := by have := P.peak_le 3;omega
  obtain ⟨t,ht⟩ := check_five ⟨_,u⟩ ⟨_,v⟩ e
  apply P.cubic_pattern (t:=t) hw
  · apply P.from_match hn.le
    rw [hn]
    exact ht
  · intro h;omega

lemma end_sq {i : ℕ} (hn : P.n=4) (hw : P.IsPower 2) (hi : i≤4)
    (e : TwoCol 4 2 (P.peak 2) (P.peak 3) i=1) : IsSquare (P.term i) := by
  have t := P.representatives hw (by decide) (show i ≤ P.n by omega)
  rw [P.two_basis hn.le,hn,e] at t
  simpa only [one_mul, isSquare_iff_exists_sq] using t

lemma five_square (hn : P.n=4) (hw : P.IsPower 2) : False := by
  have e := P.two_necessary hn.le hw (by decide) Nat.prime_three (by decide : 2*1=3-1)
  rw [hn] at e
  have u : P.peak 2 < 6 := by have := P.peak_le 2;omega
  have v : P.peak 3 < 6 := by have := P.peak_le 3;omega
  obtain ⟨y,hy⟩ := (show ∃ y : ℕ, P.total = y^2 from hw)
  rw [total,hn,show 4+1=5 by rfl] at hy
  simp only [prod_range_succ,prod_range_zero,one_mul] at hy
  rcases check_square_five ⟨_,u⟩ ⟨_,v⟩ e with h|h
  · obtain ⟨z,hz⟩ := (isSquare_iff_exists_sq _).mp (P.end_sq hn hw (show 0 ≤ 4 by decide) h)
    have zp : 0 < z := Nat.pos_of_ne_zero (by intro a;have := P.term_pos 0;rw [a] at hz;norm_num at hz;omega)
    apply euler (P.term_pos 1) P.hd
    apply remove_square zp
    apply (isSquare_iff_exists_sq _).mpr
    refine ⟨y,?_⟩
    rw [←hz,←hy]
    unfold term;ring
  · obtain ⟨z,hz⟩ := (isSquare_iff_exists_sq _).mp (P.end_sq hn hw (show 4 ≤ 4 by decide) h)
    have zp : 0 < z := Nat.pos_of_ne_zero (by intro a;have := P.term_pos 4;rw [a] at hz;norm_num at hz;omega)
    apply euler P.ha P.hd
    apply remove_square zp
    apply (isSquare_iff_exists_sq _).mpr
    refine ⟨y,?_⟩
    rw [←hz,←hy]
    unfold term;ring
end AP

theorem five_small {q : ℕ} (hq : q = 2 ∨ q = 3) : Step672.NoPower 5 q := by
  intro a d ha hd hc y eq
  let P : AP := ⟨a,d,4,ha,hd,by decide,hc⟩
  have hw : P.IsPower q := ⟨y,eq⟩
  rcases hq with rfl|rfl
  · exact P.five_square rfl hw
  · exact P.five_cube rfl hw
end Next672
#print axioms Next672.five_small
