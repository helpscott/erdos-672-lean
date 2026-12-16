import Next672.OctEnd
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
set_option linter.style.longLine false
namespace Next672.Oct
theorem class_17_6 : Classified 5 17 := by
  have fit : FitsRows 5 17 := by decide +kernel
  have h0 := start 5 17
  have h1 := extend fit h0 [2, 3, 5] (seeds 5 17)
    ⟨103,6,64,0xc0209010000000109020c0a0e03010d010b0e0f04040702080e0602100c070f0a100c0504050a0809030b09060f050706030d00000d0b081010080b0d00000d030607050f06090b0309080a0504050c100a0f070c1002060e08020704040f0e0b010d01030e0a0c0209010000⟩ (by decide +kernel)
  exact finish fit h1 (by decide +kernel)
#print axioms class_17_6
theorem class_17_7 : Classified 6 17 := by
  have fit : FitsRows 6 17 := by decide +kernel
  have h0 := start 6 17
  have h1 := extend fit h0 [2, 3, 5] (seeds 6 17)
    ⟨103,6,64,0xa0c0209010000000109020c0a0e03010d010b0e0f04040702080e0602100c070f0a100c0504050a0809030b09060f050706030d00000d0b081010080b0d00000d030607050f06090b0309080a0504050c100a0f070c1002060e08020704040f0e0b010d01030e0a0c0209010000⟩ (by decide +kernel)
  exact finish fit h1 (by decide +kernel)
#print axioms class_17_7
theorem class_17_8 : Classified 7 17 := by
  have fit : FitsRows 7 17 := by decide +kernel
  have h0 := start 7 17
  have h1 := extend fit h0 [2, 3, 5, 7] (seeds 7 17)
    ⟨103,6,64,0xe0a0c0209010000000109020c0a0e03010d010b0e0f04040702080e0602100c070f0a100c0504050a0809030b09060f050706030d00000d0b081010080b0d00000d030607050f06090b0309080a0504050c100a0f070c1002060e08020704040f0e0b010d01030e0a0c0209010000⟩ (by decide +kernel)
  exact finish fit h1 (by decide +kernel)
#print axioms class_17_8
theorem class_17_9 : Classified 8 17 := by
  have fit : FitsRows 8 17 := by decide +kernel
  have h0 := start 8 17
  have h1 := extend fit h0 [2, 3, 5, 7] (seeds 8 17)
    ⟨103,6,64,0x30e0a0c0209010000000109020c0a0e03010d010b0e0f04040702080e0602100c070f0a100c0504050a0809030b09060f050706030d00000d0b081010080b0d00000d030607050f06090b0309080a0504050c100a0f070c1002060e08020704040f0e0b010d01030e0a0c0209010000⟩ (by decide +kernel)
  exact finish fit h1 (by decide +kernel)
#print axioms class_17_9
end Next672.Oct
