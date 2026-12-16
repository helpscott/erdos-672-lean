import Next672.OctEnd
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
set_option linter.style.longLine false
namespace Next672.Oct
theorem class_11_10 : Classified 9 11 := by
  have fit : FitsRows 9 11 := by decide +kernel
  have h0 := start 9 11
  have h1 := extend fit h0 [2, 3, 5, 7] (seeds 9 11)
    ⟨23,2,4,0x5030409060208010000000108020609040305070a0a0705030409060208010000⟩ (by decide +kernel)
  exact finish fit h1 (by decide +kernel)
#print axioms class_11_10
theorem class_11_11 : Classified 10 11 := by
  have fit : FitsRows 10 11 := by decide +kernel
  have h0 := start 10 11
  have h1 := extend fit h0 [2, 3, 5, 7] (seeds 10 11)
    ⟨23,2,4,0x705030409060208010000000108020609040305070a0a0705030409060208010000⟩ (by decide +kernel)
  exact finish fit h1 (by decide +kernel)
#print axioms class_11_11
theorem class_11_12 : Classified 11 11 := by
  have fit : FitsRows 11 11 := by decide +kernel
  have h0 := start 11 11
  have h1 := extend fit h0 [2, 3, 5, 7, 11] (seeds 11 11)
    ⟨23,2,4,0xa0705030409060208010000000108020609040305070a0a0705030409060208010000⟩ (by decide +kernel)
  exact finish fit h1 (by decide +kernel)
#print axioms class_11_12
theorem class_11_13 : Classified 12 11 := by
  have fit : FitsRows 12 11 := by decide +kernel
  have h0 := start 12 11
  have h1 := extend fit h0 [2, 3, 5, 7, 11] (seeds 12 11)
    ⟨23,2,4,0xa0a0705030409060208010000000108020609040305070a0a0705030409060208010000⟩ (by decide +kernel)
  exact finish fit h1 (by decide +kernel)
#print axioms class_11_13
end Next672.Oct
