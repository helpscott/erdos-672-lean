import Next672.SmallCheck
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option maxRecDepth 15000
namespace Next672
theorem b19 : NoBounded 19 := smallCheck_sound (b:=8) (h:=6) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms b19

theorem b17 : NoBounded 17 := smallCheck_sound (b:=10) (h:=6) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms b17

theorem b13 : NoBounded 13 := smallCheck_sound (b:=20) (h:=6) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms b13

theorem b11 : NoBounded 11 := smallCheck_sound (b:=35) (h:=6) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms b11
end Next672
