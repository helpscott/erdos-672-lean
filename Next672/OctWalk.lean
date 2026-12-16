import Next672.OctCost
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
namespace Next672.Oct
open Finset
namespace Key
variable {n q p t : ℕ} {ps old fresh : List ℕ} {K : Key}

def walk (K : Key) (n q : ℕ) (out : List (List ℕ)) : List ℕ → List ℕ → ℕ → Bool
  | [], acc, v => if v=0 then out.contains acc else true
  | p::ps,acc,v => if K.limitCost n q (p::ps)<count (n+1) q v then true
    else (K.tickets n q p).all fun a =>
      K.walk n q out ps (a.1::acc) (plus (n+1) q v a.2)

def Covers (K : Key) (n q : ℕ) (ps : List ℕ) : Prop :=
  ps.Nodup ∧ (∀ p ∈ ps, Nat.Prime p ∧ p≤n) ∧
  (∀ p : Fin (n+1), Nat.Prime p.val → p.val ∉ ps → K.digit p.val%q=0)
instance (K : Key) (n q : ℕ) (ps : List ℕ) : Decidable (K.Covers n q ps) := by
  unfold Covers;infer_instance

def stage (K : Key) (n q : ℕ) (old fresh : List ℕ) (A B : List (ℕ → ℕ)) :=
  let out := B.map (sig n q (fresh.reverse++old))
  K.tests n q fun v => A.all fun f =>
    K.walk n q out fresh (sig n q old f) (plus (n+1) q v (K.discount n q f old))

lemma net_bill (h : K.Covers n q (old++fresh)) (f : ℕ → ℕ) :
    K.net n q f = K.bill n q f old + K.bill n q f fresh := by
  have sub : (old++fresh).toFinset ⊆ smallPrimes n := by
    intro p hp
    have d := h.2.1 p (List.mem_toFinset.mp hp)
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le d.2),d.1⟩
  have e : ∑ p ∈ (old++fresh).toFinset, K.value n q p (f p) =
      ∑ p ∈ smallPrimes n, K.value n q p (f p) := by
    apply sum_subset sub
    intro p hp np
    have a := h.2.2 ⟨p,mem_range.mp (mem_filter.mp hp).1⟩ (mem_filter.mp hp).2
      (fun m => np (List.mem_toFinset.mpr m))
    have z : K.chi q p=0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mod_eq_zero a)
    funext i
    rw [value,z,zero_mul,Pi.zero_apply]
  rw [List.sum_toFinset _ h.1,List.map_append,List.sum_append] at e
  rw [bill,bill,e]
  funext i
  simp [net,value,Finset.sum_apply]

variable [NeZero q]
theorem walk_true (fit : FitsRows n q) (pr : ∀ p ∈ ps, Nat.Prime p)
    {f : ℕ → ℕ} (l : ∀ p, f p≤n+1) (out : List (List ℕ)) (acc : List ℕ)
    (h : K.walk n q out ps acc (code (n+1) (K.bill n q f ps))=true) :
    sig n q ps.reverse f ++ acc ∈ out := by
  induction ps generalizing acc with
  | nil =>
    simpa [walk,bill,sig] using h
  | cons p ps ih =>
    rw [walk,ite_eq_right (not_lt.mpr (K.bound fit pr l))] at h
    have e := List.all_eq_true.mp h _ (K.tickets_mem q p (l p))
    dsimp only at e
    rw [debit_eq K fit.1 (pr p List.mem_cons_self),code_plus fit.2.1,bill_cons,
      add_right_comm,add_neg_cancel,zero_add] at e
    simpa [sig] using ih (fun r hr => pr r (List.mem_cons_of_mem _ hr)) _ e

theorem stage_true {P : AP} {A B : List (ℕ → ℕ)} (fit : FitsRows P.n q)
    (h : K.Valid P.n q) (u : K.Padded P.n q) (c : K.Covers P.n q (old++fresh))
    (t : K.stage P.n q old fresh A B=true)
    (hw : P.IsPower q) (ha : Extends P.n q old P.peak A) :
    Extends P.n q (fresh.reverse++old) P.peak B := by
  obtain ⟨f,hf,eq⟩ := List.mem_map.mp ha
  unfold stage at t
  dsimp only at t
  have e := List.all_eq_true.mp (tests_true h u fit.2.1 fit.2.2 hw _ t) f hf
  have pr₁ (p : ℕ) (hp : p ∈ old) := (c.2.1 p (List.mem_append.mpr (.inl hp))).1
  have pr₂ (p : ℕ) (hp : p ∈ fresh) := (c.2.1 p (List.mem_append.mpr (.inr hp))).1
  rw [K.discount_eq fit pr₁ eq,code_plus fit.2.1,net_bill c,
    add_right_comm,add_neg_cancel,zero_add,eq] at e
  have v := walk_true fit pr₂ P.peak_le _ _ e
  simpa only [Extends,sig,List.map_append] using v
end Key
end Next672.Oct
#print axioms Next672.Oct.Key.stage_true
