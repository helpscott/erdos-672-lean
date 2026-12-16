import Next672.OctEnd
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
set_option linter.style.longLine false
namespace Next672.Oct
theorem class_2_14 : Classified 13 2 := by
  have fit : FitsRows 13 2 := by decide +kernel
  have h0 := start 13 2
  have h1 := extend fit h0 [3, 11, 13] (seeds 13 2)
    ⟨31,15,30,0x10101000000000100000100000001010001010001010101000000010001000101010000000001000001000000⟩ (by decide +kernel)
  have h2 := extend fit h1 [5, 7] (seeds 13 2)
    ⟨17,8,16,0x10101000001010100010000000000010001010100000101010001000000⟩ (by decide +kernel)
  have h3 := extend fit h2 [2] (seeds 13 2)
    ⟨19,9,18,0x10100010001000000000101000001000001010101000100010000000001010000⟩ (by decide +kernel)
  exact finish fit h3 (by decide +kernel)
#print axioms class_2_14
theorem class_2_15 : Classified 14 2 := by
  have fit : FitsRows 14 2 := by decide +kernel
  have h0 := start 14 2
  have h1 := extend fit h0 [5, 7, 11] (seeds 14 2)
    ⟨23,11,22,0x100000101000001000100000000000101010100010001010000010100000100010000000000⟩ (by decide +kernel)
  have h2 := extend fit h1 [3] (seeds 14 2)
    ⟨17,8,16,0x100010101000001010100010000000000010001010100000101010001000000⟩ (by decide +kernel)
  have h3 := extend fit h2 [2, 13] (seeds 14 2)
    ⟨19,9,18,0x1010100010001000000000101000001000001010101000100010000000001010000⟩ (by decide +kernel)
  exact finish fit h3 (by decide +kernel)
#print axioms class_2_15
theorem class_2_16 : Classified 15 2 := by
  have fit : FitsRows 15 2 := by decide +kernel
  have h0 := start 15 2
  have h1 := extend fit h0 [3, 11, 13] (seeds 15 2)
    ⟨31,15,30,0x100010101000000000100000100000001010001010001010101000000010001000101010000000001000001000000⟩ (by decide +kernel)
  have h2 := extend fit h1 [2] (seeds 15 2)
    ⟨19,9,18,0x101010100010001000000000101000001000001010101000100010000000001010000⟩ (by decide +kernel)
  have h3 := extend fit h2 [5, 7] (seeds 15 2)
    ⟨17,8,16,0x100010101000001010100010000000000010001010100000101010001000000⟩ (by decide +kernel)
  exact finish fit h3 (by decide +kernel)
#print axioms class_2_16
theorem class_2_17 : Classified 16 2 := by
  have fit : FitsRows 16 2 := by decide +kernel
  have h0 := start 16 2
  have h1 := extend fit h0 [3, 11, 13] (seeds 16 2)
    ⟨31,15,30,0x100010101000000000100000100000001010001010001010101000000010001000101010000000001000001000000⟩ (by decide +kernel)
  have h2 := extend fit h1 [5, 7] (seeds 16 2)
    ⟨17,8,16,0x100010101000001010100010000000000010001010100000101010001000000⟩ (by decide +kernel)
  have h3 := extend fit h2 [2] (seeds 16 2)
    ⟨19,9,18,0x101010100010001000000000101000001000001010101000100010000000001010000⟩ (by decide +kernel)
  exact finish fit h3 (by decide +kernel)
#print axioms class_2_17
end Next672.Oct
