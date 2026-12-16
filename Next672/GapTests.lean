import Next672.GapBits
import Next672.Binary
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
namespace Next672.Gap
variable {a : ℕ}

def Good (q a : ℕ) : Prop := Coeff a ∨ a=2^(q-1)

theorem clear5 (ha : Good 5 a) : Check 5 a 32768 28 rs5 := by
  rcases ha with (rfl|rfl|rfl|rfl|rfl|rfl)|rfl <;> decide +kernel

theorem clear7 (ha : Good 7 a) : Check 7 a 256 6 rs7 := by
  rcases ha with (rfl|rfl|rfl|rfl|rfl|rfl)|rfl <;> decide +kernel

end Next672.Gap
#print axioms Next672.Gap.clear5
#print axioms Next672.Gap.clear7
