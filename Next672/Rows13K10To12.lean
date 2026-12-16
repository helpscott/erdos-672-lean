import Next672.OctEnd
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
set_option linter.style.longLine false
namespace Next672.Oct
theorem class_13_10 : Classified 9 13 := by
  have fit : FitsRows 9 13 := by decide +kernel
  have h0 := start 9 13
  have h1 := extend fit h0 [2, 3, 5, 7] (seeds 9 13)
    ⟨53,4,16,0x80301050802040100000001040208050103080906060b020c040a090b0a05070007030c0c03070007050a0b090a040c020b06060908030105080204010000⟩ (by decide +kernel)
  exact finish fit h1 (by decide +kernel)
#print axioms class_13_10
theorem class_13_11 : Classified 10 13 := by
  have fit : FitsRows 10 13 := by decide +kernel
  have h0 := start 10 13
  have h1 := extend fit h0 [2, 3, 5, 7] (seeds 10 13)
    ⟨53,4,16,0x9080301050802040100000001040208050103080906060b020c040a090b0a05070007030c0c03070007050a0b090a040c020b06060908030105080204010000⟩ (by decide +kernel)
  exact finish fit h1 (by decide +kernel)
#print axioms class_13_11
theorem class_13_12 : Classified 11 13 := by
  have fit : FitsRows 11 13 := by decide +kernel
  have h0 := start 11 13
  have h1 := extend fit h0 [2, 3, 5, 7, 11] (seeds 11 13)
    ⟨53,4,16,0x609080301050802040100000001040208050103080906060b020c040a090b0a05070007030c0c03070007050a0b090a040c020b06060908030105080204010000⟩ (by decide +kernel)
  exact finish fit h1 (by decide +kernel)
#print axioms class_13_12
end Next672.Oct
