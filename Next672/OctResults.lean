import Next672.Listed
import Next672.Rows11K10To13
import Next672.Rows11K6To9
import Next672.Rows13K10To12
import Next672.Rows13K6To9
import Next672.Rows17K10To12
import Next672.Rows17K6To9
import Next672.Rows19K10To12
import Next672.Rows19K6To9
import Next672.Rows5K10To13
import Next672.Rows5K14To16
import Next672.Rows5K6To9
import Next672.Rows7K10To13
import Next672.Rows7K14To14
import Next672.Rows7K6To9
import Next672.Rows2K10To13
import Next672.Rows2K14To17
import Next672.Rows2K18To21
import Next672.Rows2K22To23
import Next672.Rows2K24To25
import Next672.Rows2K26To27
import Next672.Rows2K28To29
import Next672.Rows3K10To13
import Next672.Rows3K14To15
import Next672.Rows3K16To17
import Next672.Rows3K18To19
import Next672.Rows3K6To9
import Next672.Rows2K30To31
import Next672.Rows2K32To33
import Next672.Rows2K34To35
import Next672.Rows2K36To37
import Next672.Rows2K38To39
import Next672.Rows2K40To41
import Next672.Rows2K42To43
import Next672.Rows3K20To20
import Next672.Rows3K21To21
import Next672.Rows3K22To22
import Next672.Rows3K23To23
import Next672.Rows3K24To24
import Next672.Rows3K25To25
import Next672.Rows3K26To26
import Next672.Rows3K27To27
import Next672.Rows3K28To28
import Next672.Rows3K29To29
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace Next672.Oct
open Step672 (NoPower)
variable {n q k : ℕ}

theorem Classified.listed (cl : Classified n q) (hn : 3 ≤ n) (hq : Listed q) :
    NoPower (n+1) q := by
  intro a d ha hd hc y e
  let P : AP := ⟨a,d,n,ha,hd,hn,hc⟩
  have hw : P.IsPower q := ⟨y,e⟩
  obtain ⟨_,_,h⟩ := cl P rfl hw
  exact P.listed_pattern hw h hq

theorem Classified.cubic (cl : Classified n 3) (hn : 3 ≤ n) (h : n=5 ∨ n=6 → No150) :
    NoPower (n+1) 3 := by
  intro a d ha hd hc y e
  let P : AP := ⟨a,d,n,ha,hd,hn,hc⟩
  have hw : P.IsPower 3 := ⟨y,e⟩
  obtain ⟨_,_,t⟩ := cl P rfl hw
  exact P.cubic_pattern hw t h

theorem class_cube (lo : 6 ≤ k) (hi : k ≤ 29) : Classified (k-1) 3 := by
  interval_cases k
  · exact class_3_6
  · exact class_3_7
  · exact class_3_8
  · exact class_3_9
  · exact class_3_10
  · exact class_3_11
  · exact class_3_12
  · exact class_3_13
  · exact class_3_14
  · exact class_3_15
  · exact class_3_16
  · exact class_3_17
  · exact class_3_18
  · exact class_3_19
  · exact class_3_20
  · exact class_3_21
  · exact class_3_22
  · exact class_3_23
  · exact class_3_24
  · exact class_3_25
  · exact class_3_26
  · exact class_3_27
  · exact class_3_28
  · exact class_3_29

theorem medium_cube (lo : 8 ≤ k) (hi : k ≤ 29) : NoPower k 3 := by
  have e := (class_cube (by omega : 6≤k) hi).cubic (by omega) (by intro e;omega)
  rwa [Nat.sub_add_cancel (by omega : 1 ≤ k)] at e

theorem small_square_class (lo : 10 ≤ k) (hi : k ≤ 43) : Classified (k-1) 2 := by
  interval_cases k
  · exact class_2_10
  · exact class_2_11
  · exact class_2_12
  · exact class_2_13
  · exact class_2_14
  · exact class_2_15
  · exact class_2_16
  · exact class_2_17
  · exact class_2_18
  · exact class_2_19
  · exact class_2_20
  · exact class_2_21
  · exact class_2_22
  · exact class_2_23
  · exact class_2_24
  · exact class_2_25
  · exact class_2_26
  · exact class_2_27
  · exact class_2_28
  · exact class_2_29
  · exact class_2_30
  · exact class_2_31
  · exact class_2_32
  · exact class_2_33
  · exact class_2_34
  · exact class_2_35
  · exact class_2_36
  · exact class_2_37
  · exact class_2_38
  · exact class_2_39
  · exact class_2_40
  · exact class_2_41
  · exact class_2_42
  · exact class_2_43

theorem smaller_square (lo : 13 ≤ k) (hi : k ≤ 43) : NoPower k 2 := by
  have e := (small_square_class (by omega : 10≤k) hi).square (by omega)
  rwa [Nat.sub_add_cancel (by omega : 1 ≤ k)] at e

theorem class_odd (lo : 6≤k)
    (hi : (q=5 ∧ k≤16) ∨ (q=7 ∧ k≤14) ∨ (q=11 ∧ k≤13) ∨
      ((q=13 ∨ q=17 ∨ q=19) ∧ k≤12)) : Classified (k-1) q := by
  rcases hi with ⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl|rfl|rfl,h⟩
  · interval_cases k
    · exact class_5_6
    · exact class_5_7
    · exact class_5_8
    · exact class_5_9
    · exact class_5_10
    · exact class_5_11
    · exact class_5_12
    · exact class_5_13
    · exact class_5_14
    · exact class_5_15
    · exact class_5_16
  · interval_cases k
    · exact class_7_6
    · exact class_7_7
    · exact class_7_8
    · exact class_7_9
    · exact class_7_10
    · exact class_7_11
    · exact class_7_12
    · exact class_7_13
    · exact class_7_14
  · interval_cases k
    · exact class_11_6
    · exact class_11_7
    · exact class_11_8
    · exact class_11_9
    · exact class_11_10
    · exact class_11_11
    · exact class_11_12
    · exact class_11_13
  · interval_cases k
    · exact class_13_6
    · exact class_13_7
    · exact class_13_8
    · exact class_13_9
    · exact class_13_10
    · exact class_13_11
    · exact class_13_12
  · interval_cases k
    · exact class_17_6
    · exact class_17_7
    · exact class_17_8
    · exact class_17_9
    · exact class_17_10
    · exact class_17_11
    · exact class_17_12
  · interval_cases k
    · exact class_19_6
    · exact class_19_7
    · exact class_19_8
    · exact class_19_9
    · exact class_19_10
    · exact class_19_11
    · exact class_19_12

theorem listed_complete (lo : 6≤k)
    (hi : (q=5 ∧ k≤16) ∨ (q=7 ∧ k≤14) ∨ (q=11 ∧ k≤13) ∨
      ((q=13 ∨ q=17 ∨ q=19) ∧ k≤12)) : NoPower k q := by
  have e := (class_odd lo hi).listed (by omega) (by unfold Listed;omega)
  rwa [Nat.sub_add_cancel (by omega : 1 ≤ k)] at e
end Next672.Oct
#print axioms Next672.Oct.listed_complete
#print axioms Next672.Oct.medium_cube
#print axioms Next672.Oct.smaller_square
