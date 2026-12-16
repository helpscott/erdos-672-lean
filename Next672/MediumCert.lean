import Next672.High
import Next672.OddHeight
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000
namespace Next672
open Real Finset
namespace AP

def needed (n : ℕ) := if n = 3 then 37 else if n = 4 then 31 else if n ≤ 8 then 29 else 23
def bump (n : ℕ) := if n ≤ 17 then 0 else 6
def floorPrime (n : ℕ) := ([0,2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,
  71,73,79,83,83,89,97,101,103,107,109,113,127,131] : List ℕ)[n]?.getD 0

def Cert (n : ℕ) : Prop :=
  let z := floorPrime n
  let m := needed n
  23 ≤ m ∧ n < z ∧ 5 ≤ z ∧
  m * ((range z).filter Nat.Prime).card ≤ (m-1)*n ∧
  2^(397*(n-1)+127*bump n) * n^(7*(n-1)) * n.factorial^127 <
    z^(7*m*(n-1))
instance (n : ℕ) : Decidable (Cert n) := by unfold Cert; infer_instance

theorem cert (n : ℕ) (h : 3 ≤ n) (h' : n ≤ 33) : Cert n := by
  have a : ∀ i : Fin 34, 3 ≤ i.val → Cert i.val := by decide +kernel
  exact a ⟨n,by omega⟩ h

theorem primes_eq (n : ℕ) (h : 1 ≤ n) :
    Nat.primesLE (n-1) = (range n).filter Nat.Prime := by
  ext p
  rw [Nat.mem_primesLE,mem_filter,mem_range,show p ≤ n-1 ↔ p < n by omega]

lemma ample {n : ℕ} (lo : 3 ≤ n) (hi : n ≤ 33) :
    (((n:ℝ)-1) * (397 * log 2 + 7*log n)) +
        127 * ((bump n:ℝ) * log 2 + log (n.factorial:ℝ)) <
      ((n:ℝ)-1)* (7*(needed n:ℝ)*log (floorPrime n)) := by
  obtain ⟨hm,hz,_,_,h⟩ := cert n lo hi
  have fp := Nat.factorial_pos n
  have a : (2:ℝ)^(397*(n-1)+127*bump n) * (n:ℝ)^(7*(n-1)) * (n.factorial:ℝ)^127 <
      (floorPrime n:ℝ)^(7*needed n*(n-1)) := by exact_mod_cast h
  have hn : 0 < n := by omega
  have t := Real.log_lt_log (by positivity) a
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_pow,log_pow,log_pow] at t
  push_cast [Nat.cast_sub (show 1 ≤ n by omega)] at t
  linarith only [t]

end AP
end Next672
#print axioms Next672.AP.cert
#print axioms Next672.AP.ample
