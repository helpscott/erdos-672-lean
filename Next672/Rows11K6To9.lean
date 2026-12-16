import Next672.OctEnd
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
set_option linter.style.longLine false
namespace Next672.Oct
theorem class_11_6 : Classified 5 11 := by
  have fit : FitsRows 5 11 := by decide +kernel
  have h0 := start 5 11
  have h1 := extend fit h0 [2, 3, 5] (seeds 5 11)
    ⟨23,2,4,0x60208010000000108020609040305070a0a0705030409060208010000⟩ (by decide +kernel)
  exact finish fit h1 (by decide +kernel)
#print axioms class_11_6
theorem class_11_7 : Classified 6 11 := by
  have fit : FitsRows 6 11 := by decide +kernel
  have h0 := start 6 11
  have h1 := extend fit h0 [2, 3, 5] (seeds 6 11)
    ⟨23,2,4,0x9060208010000000108020609040305070a0a0705030409060208010000⟩ (by decide +kernel)
  exact finish fit h1 (by decide +kernel)
#print axioms class_11_7
theorem class_11_8 : Classified 7 11 := by
  have fit : FitsRows 7 11 := by decide +kernel
  have h0 := start 7 11
  have h1 := extend fit h0 [2, 3, 5, 7] (seeds 7 11)
    ⟨23,2,4,0x409060208010000000108020609040305070a0a0705030409060208010000⟩ (by decide +kernel)
  exact finish fit h1 (by decide +kernel)
#print axioms class_11_8
theorem class_11_9 : Classified 8 11 := by
  have fit : FitsRows 8 11 := by decide +kernel
  have h0 := start 8 11
  have h1 := extend fit h0 [2, 3, 5, 7] (seeds 8 11)
    ⟨23,2,4,0x30409060208010000000108020609040305070a0a0705030409060208010000⟩ (by decide +kernel)
  exact finish fit h1 (by decide +kernel)
#print axioms class_11_9
end Next672.Oct
