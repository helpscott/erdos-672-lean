import Next672.OctEnd
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
set_option linter.style.longLine false
namespace Next672.Oct
theorem class_3_10 : Classified 9 3 := by
  have fit : FitsRows 9 3 := by decide +kernel
  have h0 := start 9 3
  have h1 := extend fit h0 [2, 7] (seeds 9 3)
    ⟨67,22,37,0x20100020001000000010002000102000001020201000001010101020200010000020001020102020202020201020100020000010002020101010100000102020100000201000200010000⟩ (by decide +kernel)
  have h2 := extend fit h1 [3] (seeds 9 3)
    ⟨13,4,3,0x200020200020101000000010102000202000201010000⟩ (by decide +kernel)
  have h3 := extend fit h2 [5] (seeds 9 3)
    ⟨19,6,7,0x200000201020101000000010102010200000202000002010201010000⟩ (by decide +kernel)
  exact finish fit h3 (by decide +kernel)
#print axioms class_3_10
theorem class_3_11 : Classified 10 3 := by
  have fit : FitsRows 10 3 := by decide +kernel
  have h0 := start 10 3
  have h1 := extend fit h0 [2, 7] (seeds 10 3)
    ⟨67,22,37,0x10000020100020001000000010002000102000001020201000001010101020200010000020001020102020202020201020100020000010002020101010100000102020100000201000200010000⟩ (by decide +kernel)
  have h2 := extend fit h1 [3] (seeds 10 3)
    ⟨13,4,3,0x10200020200020101000000010102000202000201010000⟩ (by decide +kernel)
  have h3 := extend fit h2 [5] (seeds 10 3)
    ⟨19,6,7,0x20200000201020101000000010102010200000202000002010201010000⟩ (by decide +kernel)
  exact finish fit h3 (by decide +kernel)
#print axioms class_3_11
theorem class_3_12 : Classified 11 3 := by
  have fit : FitsRows 11 3 := by decide +kernel
  have h0 := start 11 3
  have h1 := extend fit h0 [2, 5, 11] (seeds 11 3)
    ⟨73,24,64,0x2000000000102020001000000010002020100000000020201010201000101010000020001020002010001020201020202020102020100010200020100020000010101000102010102020000000001020200010000⟩ (by decide +kernel)
  have h2 := extend fit h1 [3] (seeds 11 3)
    ⟨19,6,7,0x20200000201020101000000010102010200000202000002010201010000⟩ (by decide +kernel)
  have h3 := extend fit h2 [7] (seeds 11 3)
    ⟨13,4,3,0x1010200020200020101000000010102000202000201010000⟩ (by decide +kernel)
  exact finish fit h3 (by decide +kernel)
#print axioms class_3_12
theorem class_3_13 : Classified 12 3 := by
  have fit : FitsRows 12 3 := by decide +kernel
  have h0 := start 12 3
  have h1 := extend fit h0 [2, 3, 5] (seeds 12 3)
    ⟨19,6,7,0x20200000201020101000000010102010200000202000002010201010000⟩ (by decide +kernel)
  have h2 := extend fit h1 [11] (seeds 12 3)
    ⟨73,24,64,0x202000000000102020001000000010002020100000000020201010201000101010000020001020002010001020201020202020102020100010200020100020000010101000102010102020000000001020200010000⟩ (by decide +kernel)
  have h3 := extend fit h2 [7] (seeds 12 3)
    ⟨13,4,3,0x1010200020200020101000000010102000202000201010000⟩ (by decide +kernel)
  exact finish fit h3 (by decide +kernel)
#print axioms class_3_13
end Next672.Oct
