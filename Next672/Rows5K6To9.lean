import Next672.OctEnd
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
set_option linter.style.longLine false
namespace Next672.Oct
theorem class_5_6 : Classified 5 5 := by
  have fit : FitsRows 5 5 := by decide +kernel
  have h0 := start 5 5
  have h1 := extend fit h0 [2, 5] (seeds 5 5)
    ⟨41,8,10,0x202000100000001000202010403000303020100020403010404040401030402000102030300030401020200010000⟩ (by decide +kernel)
  have h2 := extend fit h1 [3] (seeds 5 5)
    ⟨11,2,4,0x402030100000001030204040203010000⟩ (by decide +kernel)
  exact finish fit h2 (by decide +kernel)
#print axioms class_5_6
theorem class_5_7 : Classified 6 5 := by
  have fit : FitsRows 6 5 := by decide +kernel
  have h0 := start 6 5
  have h1 := extend fit h0 [2, 5] (seeds 6 5)
    ⟨41,8,10,0x10202000100000001000202010403000303020100020403010404040401030402000102030300030401020200010000⟩ (by decide +kernel)
  have h2 := extend fit h1 [3] (seeds 6 5)
    ⟨11,2,4,0x40402030100000001030204040203010000⟩ (by decide +kernel)
  exact finish fit h2 (by decide +kernel)
#print axioms class_5_7
theorem class_5_8 : Classified 7 5 := by
  have fit : FitsRows 7 5 := by decide +kernel
  have h0 := start 7 5
  have h1 := extend fit h0 [2, 5, 7] (seeds 7 5)
    ⟨41,8,10,0x4010202000100000001000202010403000303020100020403010404040401030402000102030300030401020200010000⟩ (by decide +kernel)
  have h2 := extend fit h1 [3] (seeds 7 5)
    ⟨11,2,4,0x2040402030100000001030204040203010000⟩ (by decide +kernel)
  exact finish fit h2 (by decide +kernel)
#print axioms class_5_8
theorem class_5_9 : Classified 8 5 := by
  have fit : FitsRows 8 5 := by decide +kernel
  have h0 := start 8 5
  have h1 := extend fit h0 [2, 3, 7] (seeds 8 5)
    ⟨31,6,2,0x3020000020401000000010402000002030301020104030404030401020103030200000204010000⟩ (by decide +kernel)
  have h2 := extend fit h1 [5] (seeds 8 5)
    ⟨11,2,4,0x302040402030100000001030204040203010000⟩ (by decide +kernel)
  exact finish fit h2 (by decide +kernel)
#print axioms class_5_9
end Next672.Oct
