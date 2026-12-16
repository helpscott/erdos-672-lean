import Next672.SQShort
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 50000000
set_option maxRecDepth 60000
namespace Next672.SQ


theorem short5 : Oct.Classified 5 2 := result _ (by decide) (by decide +kernel)
theorem short6 : Oct.Classified 6 2 := result _ (by decide) (by decide +kernel)
theorem short7 : Oct.Classified 7 2 := result _ (by decide) (by decide +kernel)
theorem short8 : Oct.Classified 8 2 := result _ (by decide) (by decide +kernel)
end Next672.SQ
#print axioms Next672.SQ.short8
