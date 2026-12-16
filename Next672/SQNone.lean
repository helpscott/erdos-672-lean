import Next672.SQDescent
import Next672.SQDLow
import Next672.SQDMid
import Next672.SQDHigh
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
namespace Next672.SQ


theorem no6 : ∀ t, ¬sol 20 5 t :=
  descent (by decide) (by decide) (by decide +kernel) [(8,2),(3,3)] disc6

theorem no7 : ∀ t, ¬sol 6 1 t :=
  descent (by decide) (by decide) (by decide +kernel) [(8,2),(3,3),(5,5),(16,2)] disc7

theorem no8 : ∀ t, ¬sol 50 8 t :=
  descent (by decide) (by decide) (by decide +kernel) [(8,2),(3,3),(5,5),(7,7),(16,2)] disc8

theorem no9 : ∀ t, ¬sol 189 84 t :=
  descent (by decide) (by decide) (by decide +kernel) [(8,2),(5,5),(9,3)] disc9

theorem no11 : ∀ t, ¬sol 10 3 t :=
  descent (by decide) (by decide) (by decide +kernel) [(8,2),(3,3),(5,5),(7,7),(16,2)] disc11

theorem no12 : ∀ t, ¬sol 441 56 t :=
  descent (by decide) (by decide) (by decide +kernel) [(8,2),(3,3),(5,5),(16,2),(49,7)] disc12

end Next672.SQ
#print axioms Next672.SQ.no12
