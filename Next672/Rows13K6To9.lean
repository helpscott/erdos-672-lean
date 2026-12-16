import Next672.OctEnd
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
set_option linter.style.longLine false
namespace Next672.Oct
theorem class_13_6 : Classified 5 13 := by
  have fit : FitsRows 5 13 := by decide +kernel
  have h0 := start 5 13
  have h1 := extend fit h0 [2, 3, 5] (seeds 5 13)
    ⟨53,4,16,0x802040100000001040208050103080906060b020c040a090b0a05070007030c0c03070007050a0b090a040c020b06060908030105080204010000⟩ (by decide +kernel)
  exact finish fit h1 (by decide +kernel)
#print axioms class_13_6
theorem class_13_7 : Classified 6 13 := by
  have fit : FitsRows 6 13 := by decide +kernel
  have h0 := start 6 13
  have h1 := extend fit h0 [2, 3, 5] (seeds 6 13)
    ⟨53,4,16,0x50802040100000001040208050103080906060b020c040a090b0a05070007030c0c03070007050a0b090a040c020b06060908030105080204010000⟩ (by decide +kernel)
  exact finish fit h1 (by decide +kernel)
#print axioms class_13_7
theorem class_13_8 : Classified 7 13 := by
  have fit : FitsRows 7 13 := by decide +kernel
  have h0 := start 7 13
  have h1 := extend fit h0 [2, 3, 5, 7] (seeds 7 13)
    ⟨53,4,16,0x1050802040100000001040208050103080906060b020c040a090b0a05070007030c0c03070007050a0b090a040c020b06060908030105080204010000⟩ (by decide +kernel)
  exact finish fit h1 (by decide +kernel)
#print axioms class_13_8
theorem class_13_9 : Classified 8 13 := by
  have fit : FitsRows 8 13 := by decide +kernel
  have h0 := start 8 13
  have h1 := extend fit h0 [2, 3, 5, 7] (seeds 8 13)
    ⟨53,4,16,0x301050802040100000001040208050103080906060b020c040a090b0a05070007030c0c03070007050a0b090a040c020b06060908030105080204010000⟩ (by decide +kernel)
  exact finish fit h1 (by decide +kernel)
#print axioms class_13_9
end Next672.Oct
