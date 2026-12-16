import Next672.SQCheck
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 80000000
set_option maxRecDepth 60000
namespace Next672.SQ

theorem disc9 : discharge 189 84 [(8,2),(5,5),(9,3)] = true := by decide +kernel
end Next672.SQ
#print axioms Next672.SQ.disc9
