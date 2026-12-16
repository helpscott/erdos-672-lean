import Next672.OctRepair
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
namespace Next672.Oct
open Finset

/-- A packed signature lists the columns in the order in which they are stored. -/
def sig (n q : ℕ) (ps : List ℕ) (f : ℕ → ℕ) := ps.map fun p => word n q p (f p)

def Extends (n q : ℕ) (ps : List ℕ) (f : ℕ → ℕ) (A : List (ℕ → ℕ)) : Prop :=
  sig n q ps f ∈ A.map (sig n q ps)

def FitsRows (n q : ℕ) := n<128 ∧ q≤64 ∧ (n+1)*(q-1)<255
instance (n q : ℕ) : Decidable (FitsRows n q) := by unfold FitsRows;infer_instance

namespace Key
variable {n q p t : ℕ} {ps : List ℕ} {K : Key}

def value (K : Key) (n q p t : ℕ) : ℕ → ZMod q :=
  fun i => K.chi q p * column n q p t i

def bill (K : Key) (n q : ℕ) (f : ℕ → ℕ) (ps : List ℕ) : ℕ → ZMod q :=
  (ps.map (fun p => K.value n q p (f p))).sum

def debit (K : Key) (n q p t : ℕ) : ℕ :=
  if K.digit p%q=0 then 0 else if q=2 then word n q p t
  else changeCol n q p (q-K.digit p%q) t

def discount (K : Key) (n q : ℕ) (f : ℕ → ℕ) : List ℕ → ℕ
  | [] => 0
  | p::ps => plus (n+1) q (K.debit n q p (f p)) (K.discount n q f ps)

def tickets (K : Key) (n q p : ℕ) : List (ℕ × ℕ) :=
  ((List.range (n+2)).map (fun t => (word n q p t,K.debit n q p t))).eraseDups

def maxCost (k q : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | v::vs => max (count k q v.2) (maxCost k q vs)

def limitCost (K : Key) (n q : ℕ) : List ℕ → ℕ
  | [] => 0
  | p::ps => maxCost (n+1) q (K.tickets n q p) + K.limitCost n q ps

lemma tickets_mem (K : Key) (q p : ℕ) (l : t≤n+1) :
    (word n q p t,K.debit n q p t) ∈ K.tickets n q p :=
  List.mem_eraseDups.mpr (List.mem_map.mpr ⟨t,List.mem_range.mpr (Nat.lt_succ_of_le l),rfl⟩)

lemma maxCost_le {v : ℕ × ℕ} {vs : List (ℕ × ℕ)} (k q : ℕ) (h : v ∈ vs) :
    count k q v.2 ≤ maxCost k q vs := by
  induction vs with
  | nil => simp at h
  | cons a s ih =>
    rw [maxCost]
    rcases List.mem_cons.mp h with rfl|l
    · exact le_max_left _ _
    · exact le_trans (ih l) (le_max_right _ _)

lemma bill_cons (K : Key) (n q p : ℕ) (f : ℕ → ℕ) (ps : List ℕ) :
    K.bill n q f (p::ps) = K.value n q p (f p) + K.bill n q f ps := by
  simp [bill]

variable [NeZero q]

lemma debit_eq (K : Key) (l : n<128) (pr : p.Prime) (q t : ℕ) [NeZero q] :
    K.debit n q p t = code (n+1) (-K.value n q p t) := by
  unfold debit
  split
  · next h =>
      have e : K.chi q p=0 :=
        (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mod_eq_zero h)
      simp [value,e,code]
  · next h =>
      split
      · next e =>
          subst q
          have c : -K.chi 2 p = 1 := by
            apply ZMod.val_injective 2
            rw [neg_val,chi,ZMod.val_natCast,show K.digit p%2=1 by omega]
            decide
          rw [word_eq pr l]
          apply code_eq
          intro i _
          rw [Pi.neg_apply,value,←neg_mul,c,one_mul]
      · rw [change_eq pr l]
        apply code_eq
        intro i _
        have e : (↑(q-K.digit p%q):ZMod q) = -K.chi q p := by
          rw [Nat.cast_sub (Nat.mod_lt _ (NeZero.pos q)).le,ZMod.natCast_self,zero_sub,
            ←ZMod.val_natCast,ZMod.natCast_zmod_val]
          rfl
        rw [e,Pi.neg_apply,neg_mul];rfl

lemma discount_eq (K : Key) (fit : FitsRows n q) (pr : ∀ p ∈ ps, Nat.Prime p)
    {f g : ℕ → ℕ} (h : sig n q ps f = sig n q ps g) :
    K.discount n q f ps = code (n+1) (-K.bill n q g ps) := by
  induction ps with
  | nil => simp [bill,discount]
  | cons p ps ih =>
    have prp := pr p List.mem_cons_self
    have l := List.cons.inj (show word n q p (f p) :: sig n q ps f =
      word n q p (g p) :: sig n q ps g from h)
    have a := (word_iff fit.2.1 prp fit.1).mp l.1
    have b : K.debit n q p (f p)=code (n+1) (-K.value n q p (g p)) := by
      rw [debit_eq K fit.1 prp]
      apply code_eq
      intro i hi
      simp only [Pi.neg_apply,value,a i (Nat.le_of_lt_succ hi)]
    rw [discount,b,ih (fun p hp => pr p (List.mem_cons_of_mem _ hp)) l.2,
      code_plus fit.2.1,bill_cons,neg_add]

lemma bound (K : Key) (fit : FitsRows n q) (pr : ∀ p ∈ ps, Nat.Prime p)
    {f : ℕ → ℕ} (l : ∀ p, f p≤n+1) :
    count (n+1) q (code (n+1) (K.bill n q f ps)) ≤ K.limitCost n q ps := by
  have hk : n+1<255 := by have := fit.1;omega
  induction ps with
  | nil => rw [code_count fit.2.1 hk];simp [bill,limitCost]
  | cons p ps ih =>
    have e := maxCost_le (n+1) q (K.tickets_mem q p (l p))
    dsimp only at e
    rw [debit_eq K fit.1 (pr p List.mem_cons_self),code_count fit.2.1 hk] at e
    simp only [Pi.neg_apply,neg_eq_zero] at e
    rw [limitCost,bill_cons]
    apply le_trans (count_add fit.2.1 hk _ _)
    apply Nat.add_le_add _ (ih (fun r hr => pr r (List.mem_cons_of_mem _ hr)))
    rwa [code_count fit.2.1 hk]

end Key
end Next672.Oct
#print axioms Next672.Oct.Key.discount_eq
#print axioms Next672.Oct.Key.bound
