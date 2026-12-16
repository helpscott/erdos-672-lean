import Next672.Octets
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 10000
namespace Next672.Oct
open Finset
variable {k a i q : ℕ} {f g : ℕ → ℕ}

def flags (k a v : ℕ) : ℕ :=
  ((v+(128-a)*stripe k) &&& (128*stripe k)) >>> 7

def plus (k q x y : ℕ) : ℕ :=
  if q=2 then x ^^^ y else let v := x+y; v-q*flags k q v

def support (k q v : ℕ) : ℕ := if q=2 then v else flags k 1 v
def count (k q v : ℕ) : ℕ := support k q v % 255

lemma flags_sound (ha : a ≤ 128) (h : fits k 128 f) :
    flags k a (pack k f) = pack k (fun i => if a≤f i then 1 else 0) := by
  have t : fits k 256 (fun i => f i + (128-a)) :=
    fun i hi => by dsimp only;have := h i hi;omega
  have e : ∀ j : Fin 256, (j.val &&& 128) = if 128 ≤ j.val then 128 else 0 :=
    by decide +kernel
  have t' : (pack k (fun i => f i+(128-a)) &&& pack k (fun _ => 128)) =
      128 * pack k (fun i => if a≤f i then 1 else 0) := by
    rw [pack_and t (show fits k 256 (fun _=>128) from fun _ _ => (by decide : 128 < 256)),pack_mul]
    apply pack_eq
    intro i hi
    have m := e ⟨_,t i hi⟩
    dsimp at m
    rw [m]
    split_ifs <;> omega
  rw [flags,stripe_mul,stripe_mul,pack_add,t',Nat.shiftRight_eq_div_pow,show 2^7 = 128 by rfl,
    Nat.mul_div_cancel_left _ (by decide : 0<128)]

lemma plus_sound (hq : 0<q) (qu : q ≤ 64) (h : fits k q f) (u : fits k q g) :
    plus k q (pack k f) (pack k g) = pack k (fun i => (f i+g i)%q) := by
  unfold plus
  split
  · next he =>
      subst q
      have small : ∀ x y : Fin 2, (x.val ^^^ y.val)=(x.val+y.val)%2 := by decide +kernel
      rw [pack_xor (h.up (by decide)) (u.up (by decide))]
      exact pack_eq fun i hi => small ⟨_,h i hi⟩ ⟨_,u i hi⟩
  · have t : fits k 128 (fun i => f i+g i) :=
      fun i hi => by dsimp only;have := h i hi;have := u i hi;omega
    dsimp only
    rw [pack_add,flags_sound (by omega) t,pack_mul]
    apply Nat.sub_eq_of_eq_add
    rw [pack_add]
    apply pack_eq
    intro i hi
    have h₁ := h i hi
    have h₂ := u i hi
    split
    · next le =>
        rw [Nat.mod_eq_sub_mod le,Nat.mod_eq_of_lt (by omega : f i+g i-q<q)]
        omega
    · next lt => rw [Nat.mod_eq_of_lt (by omega : f i+g i<q)];omega

lemma support_sound (hq : q≤64) (h : fits k q f) :
    support k q (pack k f) = pack k (fun i => if f i=0 then 0 else 1) := by
  unfold support
  split
  · next e =>
      apply pack_eq
      intro i hi
      have := h i hi
      split <;> omega
  · rw [flags_sound (by decide : 1≤128) (h.up (by omega))]
    apply pack_eq
    intro i _
    split_ifs <;> omega

lemma count_sound (hq : q≤64) (hk : k<255) (h : fits k q f) :
    count k q (pack k f) = ∑ i ∈ range k, if f i=0 then 0 else 1 := by
  rw [count,support_sound hq h]
  exact sum_read (a:=2) (by intro i _; dsimp only;split <;> decide) (by omega)

def code {q : ℕ} (k : ℕ) (v : ℕ → ZMod q) := pack k (fun i => (v i).val)

variable [NeZero q]
lemma vfit (k : ℕ) (v : ℕ → ZMod q) : fits k q (fun i => (v i).val) :=
  fun i _ => ZMod.val_lt (v i)

omit [NeZero q] in
lemma code_eq {x y : ℕ → ZMod q} (e : ∀ i < k, x i=y i) :
    code k x = code k y :=
  pack_eq fun _ h => congrArg ZMod.val (e _ h)

lemma code_inj (hq : q≤64) {x y : ℕ → ZMod q} (e : code k x = code k y)
    (hi : i<k) : x i=y i :=
  ZMod.val_injective q (pack_inj ((vfit k x).up (by omega)) ((vfit k y).up (by omega)) e hi)

omit [NeZero q] in
@[simp] lemma code_zero (k : ℕ) : code (q:=q) k 0 = 0 := by simp [code]

lemma code_plus (hq : q≤64) (k : ℕ) (x y : ℕ → ZMod q) :
    plus k q (code k x) (code k y) = code k (x+y) := by
  unfold code
  rw [plus_sound (NeZero.pos q) hq (vfit k x) (vfit k y)]
  apply pack_eq
  intro i _
  simp [ZMod.val_add]

lemma code_count (hq : q≤64) (hk : k<255) (x : ℕ → ZMod q) :
    count k q (code k x) = ∑ i ∈ range k, if x i=0 then 0 else 1 := by
  rw [code,count_sound hq hk (vfit k x)]
  simp

lemma count_add (hq : q≤64) (hk : k<255) (x y : ℕ → ZMod q) :
    count k q (code k (x+y)) ≤ count k q (code k x)+count k q (code k y) := by
  rw [code_count hq hk,code_count hq hk,code_count hq hk,←sum_add_distrib]
  apply sum_le_sum
  intro i _
  simp only [Pi.add_apply]
  split_ifs <;> first | omega | simp_all

lemma code_sum (hk : k*(q-1)<255) (x : ℕ → ZMod q) :
    (↑(code k x%255) : ZMod q) = ∑ i ∈ range k, x i := by
  rw [code,sum_read (vfit k x) hk,Nat.cast_sum]
  simp

end Next672.Oct
#print axioms Next672.Oct.code_plus
#print axioms Next672.Oct.count_add
#print axioms Next672.Oct.code_sum
