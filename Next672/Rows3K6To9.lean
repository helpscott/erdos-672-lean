import Next672.OctEnd
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
set_option linter.style.longLine false
namespace Next672.Oct
theorem class_3_6 : Classified 5 3 := by
  have fit : FitsRows 5 3 := by decide +kernel
  have h0 := start 5 3
  have h1 := extend fit h0 [3, 5] (seeds 5 3 ++ [(fun p => if p=3 then 1 else if p=5 then 0 else 6),(fun p => if p=3 then 4 else if p=5 then 5 else 6)])
    ⟨31,10,25,0x2000100000000000100020101000202020102010000010201020202000101020001000000⟩ (by decide +kernel)
  have h2 := extend fit h1 [2] (seeds 5 3 ++ [(fun p => if p=2 then 1 else if p=3 then 0 else if p=5 then 0 else 6),(fun p => if p=2 then 1 else if p=3 then 1 else if p=5 then 0 else 6),(fun p => if p=2 then 4 else if p=3 then 4 else if p=5 then 5 else 6),(fun p => if p=2 then 4 else if p=3 then 5 else if p=5 then 5 else 6)])
    ⟨7,2,4,0x1020201000000010202010000⟩ (by decide +kernel)
  have h3 := extend fit h2 [] (seeds 5 3 ++ [(fun p => if p=2 then 1 else if p=3 then 1 else if p=5 then 0 else 6),(fun p => if p=2 then 4 else if p=3 then 4 else if p=5 then 5 else 6)])
    ⟨13,4,3,0x20101000000010102000202000201010000⟩ (by decide +kernel)
  have h4 := extend fit h3 [] (seeds 5 3)
    ⟨19,6,7,0x1020101000000010102010200000202000002010201010000⟩ (by decide +kernel)
  exact finish fit h4 (by decide +kernel)
#print axioms class_3_6
theorem class_3_7 : Classified 6 3 := by
  have fit : FitsRows 6 3 := by decide +kernel
  have h0 := start 6 3
  have h1 := extend fit h0 [2, 3] (seeds 6 3)
    ⟨13,4,3,0x200020101000000010102000202000201010000⟩ (by decide +kernel)
  have h2 := extend fit h1 [5] (seeds 6 3 ++ [(fun p => if p=2 then 1 else if p=3 then 1 else if p=5 then 0 else 7),(fun p => if p=2 then 5 else if p=3 then 5 else if p=5 then 6 else 7)])
    ⟨7,2,4,0x1020201000000010202010000⟩ (by decide +kernel)
  have h3 := extend fit h2 [] (seeds 6 3)
    ⟨19,6,7,0x201020101000000010102010200000202000002010201010000⟩ (by decide +kernel)
  exact finish fit h3 (by decide +kernel)
#print axioms class_3_7
theorem class_3_8 : Classified 7 3 := by
  have fit : FitsRows 7 3 := by decide +kernel
  have h0 := start 7 3
  have h1 := extend fit h0 [2, 3, 7] (seeds 7 3)
    ⟨13,4,3,0x20200020101000000010102000202000201010000⟩ (by decide +kernel)
  have h2 := extend fit h1 [5] (seeds 7 3)
    ⟨19,6,7,0x201020101000000010102010200000202000002010201010000⟩ (by decide +kernel)
  exact finish fit h2 (by decide +kernel)
#print axioms class_3_8
theorem class_3_9 : Classified 8 3 := by
  have fit : FitsRows 8 3 := by decide +kernel
  have h0 := start 8 3
  have h1 := extend fit h0 [2, 7] (seeds 8 3)
    ⟨67,22,37,0x20100020001000000010002000102000001020201000001010101020200010000020001020102020202020201020100020000010002020101010100000102020100000201000200010000⟩ (by decide +kernel)
  have h2 := extend fit h1 [3] (seeds 8 3)
    ⟨13,4,3,0x20200020101000000010102000202000201010000⟩ (by decide +kernel)
  have h3 := extend fit h2 [5] (seeds 8 3)
    ⟨19,6,7,0x201020101000000010102010200000202000002010201010000⟩ (by decide +kernel)
  exact finish fit h3 (by decide +kernel)
#print axioms class_3_9
end Next672.Oct
