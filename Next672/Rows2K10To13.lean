import Next672.OctEnd
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
set_option linter.style.longLine false
namespace Next672.Oct
theorem class_2_10 : Classified 9 2 := by
  have fit : FitsRows 9 2 := by decide +kernel
  have h0 := start 9 2
  have h1 := extend fit h0 [2, 7] (seeds 9 2)
    ⟨11,5,10,0x101010000000100000100010101000000010000⟩ (by decide +kernel)
  have h2 := extend fit h1 [3] (seeds 9 2)
    ⟨19,9,18,0x1000000000101000001000001010101000100010000000001010000⟩ (by decide +kernel)
  have h3 := extend fit h2 [5] (seeds 9 2)
    ⟨17,8,16,0x1010100010000000000010001010100000101010001000000⟩ (by decide +kernel)
  exact finish fit h3 (by decide +kernel)
#print axioms class_2_10
theorem class_2_11 : Classified 10 2 := by
  have fit : FitsRows 10 2 := by decide +kernel
  have h0 := start 10 2
  have h1 := extend fit h0 [2, 7] (seeds 10 2)
    ⟨11,5,10,0x1000101010000000100000100010101000000010000⟩ (by decide +kernel)
  have h2 := extend fit h1 [5] (seeds 10 2)
    ⟨13,6,12,0x1010101000001000000010000010101010000010000⟩ (by decide +kernel)
  have h3 := extend fit h2 [3] (seeds 10 2)
    ⟨17,8,16,0x1000001010100010000000000010001010100000101010001000000⟩ (by decide +kernel)
  exact finish fit h3 (by decide +kernel)
#print axioms class_2_11
theorem class_2_12 : Classified 11 2 := by
  have fit : FitsRows 11 2 := by decide +kernel
  have h0 := start 11 2
  have h1 := extend fit h0 [3, 11] (seeds 11 2)
    ⟨31,15,30,0x1000000000100000100000001010001010001010101000000010001000101010000000001000001000000⟩ (by decide +kernel)
  have h2 := extend fit h1 [5, 7] (seeds 11 2)
    ⟨17,8,16,0x101000001010100010000000000010001010100000101010001000000⟩ (by decide +kernel)
  have h3 := extend fit h2 [2] (seeds 11 2)
    ⟨13,6,12,0x1000001010101000001000000010000010101010000010000⟩ (by decide +kernel)
  exact finish fit h3 (by decide +kernel)
#print axioms class_2_12
theorem class_2_13 : Classified 12 2 := by
  have fit : FitsRows 12 2 := by decide +kernel
  have h0 := start 12 2
  have h1 := extend fit h0 [5, 7, 11] (seeds 12 2)
    ⟨23,11,22,0x101000001000100000000000101010100010001010000010100000100010000000000⟩ (by decide +kernel)
  have h2 := extend fit h1 [2] (seeds 12 2)
    ⟨13,6,12,0x1000001010101000001000000010000010101010000010000⟩ (by decide +kernel)
  have h3 := extend fit h2 [3] (seeds 12 2)
    ⟨17,8,16,0x10101000001010100010000000000010001010100000101010001000000⟩ (by decide +kernel)
  exact finish fit h3 (by decide +kernel)
#print axioms class_2_13
end Next672.Oct
