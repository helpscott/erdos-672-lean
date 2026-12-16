import Next672.OctEnd
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
set_option linter.style.longLine false
namespace Next672.Oct
theorem class_7_6 : Classified 5 7 := by
  have fit : FitsRows 5 7 := by decide +kernel
  have h0 := start 5 7
  have h1 := extend fit h0 [2, 3, 5] (seeds 5 7)
    ⟨29,4,16,0x102050100000001050201060503030204000406060400040203030506010205010000⟩ (by decide +kernel)
  exact finish fit h1 (by decide +kernel)
#print axioms class_7_6
theorem class_7_7 : Classified 6 7 := by
  have fit : FitsRows 6 7 := by decide +kernel
  have h0 := start 6 7
  have h1 := extend fit h0 [2, 3] (seeds 6 7)
    ⟨71,10,30,0x30002020100000001020200030603040104040300020400050502010506050004060102030305060106060106050303020106040005060501020505000402000304040104030603000202010000⟩ (by decide +kernel)
  have h2 := extend fit h1 [5] (seeds 6 7)
    ⟨29,4,16,0x60102050100000001050201060503030204000406060400040203030506010205010000⟩ (by decide +kernel)
  exact finish fit h2 (by decide +kernel)
#print axioms class_7_7
theorem class_7_8 : Classified 7 7 := by
  have fit : FitsRows 7 7 := by decide +kernel
  have h0 := start 7 7
  have h1 := extend fit h0 [2, 3, 7] (seeds 7 7)
    ⟨71,10,30,0x6030002020100000001020200030603040104040300020400050502010506050004060102030305060106060106050303020106040005060501020505000402000304040104030603000202010000⟩ (by decide +kernel)
  have h2 := extend fit h1 [5] (seeds 7 7)
    ⟨29,4,16,0x5060102050100000001050201060503030204000406060400040203030506010205010000⟩ (by decide +kernel)
  exact finish fit h2 (by decide +kernel)
#print axioms class_7_8
theorem class_7_9 : Classified 8 7 := by
  have fit : FitsRows 8 7 := by decide +kernel
  have h0 := start 8 7
  have h1 := extend fit h0 [2, 3, 7] (seeds 8 7)
    ⟨71,10,30,0x306030002020100000001020200030603040104040300020400050502010506050004060102030305060106060106050303020106040005060501020505000402000304040104030603000202010000⟩ (by decide +kernel)
  have h2 := extend fit h1 [5] (seeds 8 7)
    ⟨29,4,16,0x305060102050100000001050201060503030204000406060400040203030506010205010000⟩ (by decide +kernel)
  exact finish fit h2 (by decide +kernel)
#print axioms class_7_9
end Next672.Oct
