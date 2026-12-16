import Next672.Representatives
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
namespace Next672.Gap
variable {x y r n s q a b d z w m : ℕ}

def bits (f : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n+1 => bits f n ||| (if f n then 2^n else 0)

lemma bits_sound (f : ℕ → Bool) (h : f x = true) (l : x<n) :
    (bits f n).testBit x = true := by
  induction n with
  | zero => omega
  | succ k ih =>
    rw [bits,Nat.testBit_or]
    rcases Nat.lt_succ_iff_lt_or_eq.mp l with lt|rfl
    · rw [ih lt];rfl
    · simp [h]

def tile (r m : ℕ) : ℕ → ℕ
  | 0 => m
  | s+1 => let b := tile r m s; b ||| (b <<< (r*2^s))

lemma tile_sound (h : m.testBit (x%r) = true) (l : x<r*2^s) :
    (tile r m s).testBit x = true := by
  induction s generalizing x with
  | zero =>
    rw [pow_zero,mul_one] at l
    rw [Nat.mod_eq_of_lt l] at h
    exact h
  | succ k ih =>
    rw [tile,Nat.testBit_or,Nat.testBit_shiftLeft]
    by_cases t : x<r*2^k
    · rw [ih h t]; rfl
    · have g := le_of_not_gt t
      have h' : (x-r*2^k)%r=x%r := by
        simpa only [Nat.sub_add_cancel g] using
          (Nat.add_mul_mod_self_left (x-r*2^k) r (2^k)).symm
      rw [pow_succ,←mul_assoc] at l
      rw [decide_eq_true g,ih (x:=x-r*2^k) (by rw [h'];exact h) (by omega)]
      simp

def keep (q a d r m t : ℕ) : Bool :=
  decide (((a*(t^q+(d+r-t)^q))%r)^m%r < 2)

lemma keep_sound (pr : r.Prime) (eq : q*m=r-1)
    (e : (a:ℤ)*((x:ℤ)^q+((d:ℤ)-x)^q)=(z:ℤ)^q) :
    keep q a d r m (x%r) = true := by
  let _ : Fact r.Prime := ⟨pr⟩
  have t := Nat.mod_lt x pr.pos
  have c := congrArg (fun i : ℤ => (i:ZMod r)) e
  push_cast at c
  have hx : ((x%r:ℕ):ZMod r)=(x:ZMod r) :=
    (ZMod.natCast_eq_natCast_iff' _ _ _).mpr (Nat.mod_mod x r)
  have g : (a*((x%r)^q+(d+r-x%r)^q))%r = z^q%r := by
    apply (ZMod.natCast_eq_natCast_iff' _ _ _).mp
    rw [Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_pow,Nat.cast_pow,
      Nat.cast_sub (by omega : x%r ≤ d+r),Nat.cast_add,hx,ZMod.natCast_self,add_zero]
    exact c
  unfold keep
  rw [g,← Nat.pow_mod]
  apply decide_eq_true
  have h0 := minuscule (x:=z) (c:=1) (a:=z^q) pr eq (by simp)
  rcases h0 with h0|h0
  · have hm : m≠0 := by intro h;rw [h,mul_zero] at eq;have := pr.two_le;omega
    rw [Nat.pow_mod,h0,zero_pow hm,Nat.zero_mod];decide
  · rw [h0,one_pow,Nat.mod_eq_of_lt pr.one_lt];decide

def sieve (q a d b : ℕ) : List (ℕ × ℕ × ℕ) → ℕ
  | [] => (2^b-1) ^^^ (2^(d/2+1)-1)
  | (r,m,s)::xs => (tile r (bits (keep q a d r m) r) s) &&& sieve q a d b xs

def ok (q b : ℕ) (rs : List (ℕ × ℕ × ℕ)) : Bool :=
  rs.all fun (r,m,s) => decide (r.Prime ∧ q*m=r-1 ∧ b≤r*2^s)

lemma sieve_sound (h : x<b) (l : d<2*x)
    (e : (a:ℤ)*((x:ℤ)^q+((d:ℤ)-x)^q)=(z:ℤ)^q)
    (rs : List (ℕ × ℕ × ℕ)) (valid : ok q b rs = true) :
    (sieve q a d b rs).testBit x = true := by
  induction rs with
  | nil =>
    rw [sieve,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.testBit_two_pow_sub_one]
    simp [h,show ¬x<d/2+1 by omega]
  | cons u rs ih =>
    obtain ⟨r,m,s⟩ := u
    simp only [ok,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at valid
    obtain ⟨⟨pr,eq,sz⟩,rest⟩ := valid
    have a₀ := bits_sound _ (keep_sound pr eq e) (Nat.mod_lt x pr.pos)
    rw [sieve,Nat.testBit_and,tile_sound a₀ (h.trans_le sz),ih rest]
    rfl

def Check (q a b W : ℕ) (rs : List (ℕ × ℕ × ℕ)) : Prop :=
  ∀ i : Fin q, ∀ u : Fin W, let N := q^i.val*u.val^q
                           0<N → N<a*(2*b) → N%a=0 → sieve q a (N/a) b rs=0

instance (q a b W : ℕ) (rs : List (ℕ × ℕ × ℕ)) : Decidable (Check q a b W rs) := by
  unfold Check;infer_instance

def rs5 : List (ℕ × ℕ × ℕ) :=
  [(11,2,12),(31,6,11),(41,8,10),(61,12,10),(71,14,9),(101,20,9),
   (131,26,8),(151,30,8),(181,36,8),(191,38,8),(211,42,8)]
def rs7 : List (ℕ × ℕ × ℕ) :=
  [(29,4,4),(43,6,3),(71,10,2),(113,16,2),(127,18,2),(197,28,1)]

theorem ok5 : ok 5 32768 rs5 = true := by decide +kernel
theorem ok7 : ok 7 256 rs7 = true := by decide +kernel

end Next672.Gap
#print axioms Next672.Gap.sieve_sound
