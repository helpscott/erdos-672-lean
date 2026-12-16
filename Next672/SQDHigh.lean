import Next672.SQCheck
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 80000000
set_option maxRecDepth 60000
namespace Next672.SQ

theorem disc12 : discharge 441 56 [(8,2),(3,3),(5,5),(16,2),(49,7)] = true := by decide +kernel
end Next672.SQ
#print axioms Next672.SQ.disc12
