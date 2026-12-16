import Next672.OctEnd
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Next672.Oct
open Finset
namespace Key
variable {n q : ℕ} {K L : Key} {ps : List ℕ}

def mix (n q : ℕ) (K L : Key) : Key :=
  ⟨n+1,0,0,pack (n+1) (fun i => (K.digit i+L.digit i)%q)⟩

def Dual (n q : ℕ) (ps : List ℕ) (K L : Key) : Prop :=
  K.Valid n q ∧ K.Padded n q ∧ L.Valid n q ∧ L.Padded n q ∧
    (mix n q K L).Covers n q ([]++ps) ∧
    (K.tests n q fun x => L.tests n q fun y =>
      (mix n q K L).walk n q ((seeds n q).map (sig n q ps.reverse)) ps [] (plus (n+1) q x y)) = true

instance (n q : ℕ) (ps : List ℕ) (K L : Key) :
    Decidable (Dual n q ps K L) := by unfold Dual;infer_instance

variable [NeZero q]
theorem mix_net (fit : FitsRows n q) (K L : Key) (f : ℕ → ℕ) :
    K.net n q f + L.net n q f = (mix n q K L).net n q f := by
  funext i
  rw [Pi.add_apply,net,net,net,←sum_add_distrib]
  apply sum_congr rfl
  intro p hp
  have l := mem_range.mp (mem_filter.mp hp).1
  have vf : fits (n+1) 256 (fun i => (K.digit i+L.digit i)%q) :=
    fun i _ => (Nat.mod_lt _ (NeZero.pos q)).trans_le (by have := fit.2.1;omega)
  rw [←add_mul]
  congr 1
  change ((K.digit p:ℕ):ZMod q)+L.digit p =
    ↑(read (pack (n+1) fun i => (K.digit i+L.digit i)%q) (p%(n+1)))
  rw [Nat.mod_eq_of_lt l,read_pack vf l,←ZMod.val_natCast,ZMod.natCast_zmod_val,Nat.cast_add]

theorem dual_first (fit : FitsRows n q) (ps : List ℕ) (K L : Key) (d : Dual n q ps K L) :
    Reached n q ps.reverse (seeds n q) := by
  intro P e hw
  subst n
  obtain ⟨a,b,c,u,h,t⟩ := d
  have m := tests_true a b fit.2.1 fit.2.2 hw _ t
  have s := tests_true c u fit.2.1 fit.2.2 hw _ m
  rw [code_plus fit.2.1,mix_net fit,net_bill h] at s
  have eq : (mix P.n q K L).bill P.n q P.peak [] = 0 := by simp [bill]
  rw [eq,zero_add] at s
  have pr (p : ℕ) (hp : p ∈ ps) := (h.2.1 p (by simpa using hp)).1
  have good := walk_true fit pr P.peak_le _ _ s
  simpa [Extends] using good
end Key
end Next672.Oct
#print axioms Next672.Oct.Key.dual_first
