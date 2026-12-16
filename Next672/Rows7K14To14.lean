import Next672.OctEnd
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
set_option linter.style.longLine false
namespace Next672.Oct
theorem class_7_14 : Classified 13 7 := by
  have fit : FitsRows 13 7 := by decide +kernel
  have h0 := start 13 7
  have h1 := extend fit h0 [2, 3, 5, 11, 13] (seeds 13 7)
    ⟨43,6,21,0x30105040503000003020601000000010602030000030504050103010204040602050606050206040402010301050405030000030206010000⟩ (by decide +kernel)
  have h2 := extend fit h1 [7] (seeds 13 7)
    ⟨29,4,16,0x4000402030305060102050100000001050201060503030204000406060400040203030506010205010000⟩ (by decide +kernel)
  exact finish fit h2 (by decide +kernel)
#print axioms class_7_14
end Next672.Oct
