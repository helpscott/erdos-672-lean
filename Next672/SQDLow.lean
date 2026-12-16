import Next672.SQCheck
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 80000000
set_option maxRecDepth 60000
namespace Next672.SQ

theorem disc6 : discharge 20 5 [(8,2),(3,3)] = true := by decide +kernel
theorem disc7 : discharge 6 1 [(8,2),(3,3),(5,5),(16,2)] = true := by decide +kernel
theorem disc8 : discharge 50 8 [(8,2),(3,3),(5,5),(7,7),(16,2)] = true := by decide +kernel
theorem disc11 : discharge 10 3 [(8,2),(3,3),(5,5),(7,7),(16,2)] = true := by decide +kernel
end Next672.SQ
#print axioms Next672.SQ.disc11
