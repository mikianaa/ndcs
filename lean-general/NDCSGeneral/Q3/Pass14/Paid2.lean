import NDCSGeneral.Q3.Pass14.SharedProof
import NDCSGeneral.Q3.Pass14.Check104
import NDCSGeneral.Q3.Pass14.Check7839
import NDCSGeneral.Q3.Pass14.Check8476
import NDCSGeneral.Q3.Pass14.Check4596
import NDCSGeneral.Q3.Pass14.Check2275
import NDCSGeneral.Q3.Pass14.Check1211
import NDCSGeneral.Q3.Pass14.Check1655
import NDCSGeneral.Q3.Pass14.Check1068
import NDCSGeneral.Q3.Pass14.Check3773
import NDCSGeneral.Q3.Pass14.Check9578
import NDCSGeneral.Q3.Pass14.Check4188

namespace NDCSGeneral.Q3.Fourteen
open DP Sieve Three Grid Twenty Pure Tail After Next Eleven
set_option maxHeartbeats 50000000
set_option maxRecDepth 40000

theorem paid104 : Settled ⟨2,4,6,6⟩ bundle104 := by
  have l : rates104.all (checkLate ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨946026803119,814454603677,786588486005,1000000000000⟩ (four ⟨49,50,20,20⟩ ⟨40,23,50,51⟩ ⟨38,32,59,60⟩ ⟨60,60,60,60⟩)) := by
    simp only [rates104,List.all_append,ratesOK104_0,ratesOK104_1,Bool.and_self]
  have e : bundle104.all (checkOne ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨946026803119,814454603677,786588486005,1000000000000⟩ (four ⟨49,50,20,20⟩ ⟨40,23,50,51⟩ ⟨38,32,59,60⟩ ⟨60,60,60,60⟩) rates104) := by
    exact bundleOK104_0
  exact batch_paid permitted104 room104 l e

theorem paid7839 : Settled ⟨2,4,6,6⟩ bundle7839 := by
  have l : rates7839.all (checkLate ⟨2,4,6,6⟩ ⟨4,4,1,1⟩ ⟨40000,34864,25894,31405⟩ (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) := by
    exact ratesOK7839_0
  have e : bundle7839.all (checkOne ⟨2,4,6,6⟩ ⟨4,4,1,1⟩ ⟨40000,34864,25894,31405⟩ (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) rates7839) := by
    exact bundleOK7839_0
  exact batch_paid permitted7839 room7839 l e

theorem paid8476 : Settled ⟨2,4,6,6⟩ bundle8476 := by
  have l : rates8476.all (checkLate ⟨2,4,6,6⟩ ⟨2,3,2,3⟩ ⟨353980,360000,353529,322120⟩ (four ⟨22,20,50,31⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) := by
    exact ratesOK8476_0
  have e : bundle8476.all (checkOne ⟨2,4,6,6⟩ ⟨2,3,2,3⟩ ⟨353980,360000,353529,322120⟩ (four ⟨22,20,50,31⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) rates8476) := by
    exact bundleOK8476_0
  exact batch_paid permitted8476 room8476 l e

theorem paid4596 : Settled ⟨2,4,6,6⟩ bundle4596 := by
  have l : rates4596.all (checkLate ⟨2,4,6,6⟩ ⟨3,4,1,2⟩ ⟨100000,95830,68123,91575⟩ (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) := by
    exact ratesOK4596_0
  have e : bundle4596.all (checkOne ⟨2,4,6,6⟩ ⟨3,4,1,2⟩ ⟨100000,95830,68123,91575⟩ (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) rates4596) := by
    exact bundleOK4596_0
  exact batch_paid permitted4596 room4596 l e

theorem paid2275 : Settled ⟨2,4,6,6⟩ bundle2275 := by
  have l : rates2275.all (checkLate ⟨2,4,6,6⟩ ⟨1,1,4,4⟩ ⟨2008202112,1777600000,1762878240,2010968883⟩ (four ⟨29,22,32,50⟩ ⟨60,51,38,34⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) := by
    simp only [rates2275,List.all_append,ratesOK2275_0,ratesOK2275_1,Bool.and_self]
  have e : bundle2275.all (checkOne ⟨2,4,6,6⟩ ⟨1,1,4,4⟩ ⟨2008202112,1777600000,1762878240,2010968883⟩ (four ⟨29,22,32,50⟩ ⟨60,51,38,34⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) rates2275) := by
    exact bundleOK2275_0
  exact batch_paid permitted2275 room2275 l e

theorem paid1211 : Settled ⟨2,4,6,6⟩ bundle1211 := by
  have l : rates1211.all (checkLate ⟨2,4,6,6⟩ ⟨1,2,3,4⟩ ⟨1969788050,1984650000,1837787415,2186915832⟩ (four ⟨29,21,34,50⟩ ⟨50,46,39,39⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) := by
    simp only [rates1211,List.all_append,ratesOK1211_0,ratesOK1211_1,Bool.and_self]
  have e : bundle1211.all (checkOne ⟨2,4,6,6⟩ ⟨1,2,3,4⟩ ⟨1969788050,1984650000,1837787415,2186915832⟩ (four ⟨29,21,34,50⟩ ⟨50,46,39,39⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) rates1211) := by
    exact bundleOK1211_0
  exact batch_paid permitted1211 room1211 l e

theorem paid1655 : Settled ⟨2,4,6,6⟩ bundle1655 := by
  have l : rates1655.all (checkLate ⟨2,4,6,6⟩ ⟨3,3,1,3⟩ ⟨8902740000,8078970624,7548686915,9777170018⟩ (four ⟨24,20,36,50⟩ ⟨30,23,50,47⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) := by
    exact ratesOK1655_0
  have e : bundle1655.all (checkOne ⟨2,4,6,6⟩ ⟨3,3,1,3⟩ ⟨8902740000,8078970624,7548686915,9777170018⟩ (four ⟨24,20,36,50⟩ ⟨30,23,50,47⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) rates1655) := by
    exact bundleOK1655_0
  exact batch_paid permitted1655 room1655 l e

theorem paid1068 : Settled ⟨2,4,6,6⟩ bundle1068 := by
  have l : rates1068.all (checkLate ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨115776375,139700000,118788180,97946112⟩ (four ⟨20,20,50,30⟩ ⟨26,34,49,43⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) := by
    exact ratesOK1068_0
  have e : bundle1068.all (checkOne ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨115776375,139700000,118788180,97946112⟩ (four ⟨20,20,50,30⟩ ⟨26,34,49,43⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) rates1068) := by
    exact bundleOK1068_0
  exact batch_paid permitted1068 room1068 l e

theorem paid3773 : Settled ⟨2,4,6,6⟩ bundle3773 := by
  have l : rates3773.all (checkLate ⟨2,4,6,6⟩ ⟨2,2,2,4⟩ ⟨21920800,20600000,20603605,21159908⟩ (four ⟨27,20,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) := by
    exact ratesOK3773_0
  have e : bundle3773.all (checkOne ⟨2,4,6,6⟩ ⟨2,2,2,4⟩ ⟨21920800,20600000,20603605,21159908⟩ (four ⟨27,20,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) rates3773) := by
    exact bundleOK3773_0
  exact batch_paid permitted3773 room3773 l e

theorem paid9578 : Settled ⟨2,4,6,6⟩ bundle9578 := by
  have l : rates9578.all (checkLate ⟨2,4,6,6⟩ ⟨2,4,2,2⟩ ⟨339240,400000,364925,305536⟩ (four ⟨20,20,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) := by
    exact ratesOK9578_0
  have e : bundle9578.all (checkOne ⟨2,4,6,6⟩ ⟨2,4,2,2⟩ ⟨339240,400000,364925,305536⟩ (four ⟨20,20,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) rates9578) := by
    exact bundleOK9578_0
  exact batch_paid permitted9578 room9578 l e

theorem paid4188 : Settled ⟨2,4,6,6⟩ bundle4188 := by
  have l : rates4188.all (checkLate ⟨2,4,6,6⟩ ⟨4,3,1,2⟩ ⟨400000,324800,255376,335775⟩ (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) := by
    exact ratesOK4188_0
  have e : bundle4188.all (checkOne ⟨2,4,6,6⟩ ⟨4,3,1,2⟩ ⟨400000,324800,255376,335775⟩ (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) rates4188) := by
    exact bundleOK4188_0
  exact batch_paid permitted4188 room4188 l e

end NDCSGeneral.Q3.Fourteen
