import NDCSGeneral.Q3.Pass14.Sections
import NDCSGeneral.Q3.Pass14.Use30000
import NDCSGeneral.Q3.Pass14.Use30001
import NDCSGeneral.Q3.Pass14.Use30002
import NDCSGeneral.Q3.Pass14.Use30003
import NDCSGeneral.Q3.Pass14.Use30004
import NDCSGeneral.Q3.Pass14.Use30005
import NDCSGeneral.Q3.Pass14.Use30006
import NDCSGeneral.Q3.Pass14.Use30007
import NDCSGeneral.Q3.Pass14.Use30008
import NDCSGeneral.Q3.Pass14.Use30009

namespace NDCSGeneral.Q3.Fourteen
open DP Sieve Three Grid Twenty Pure Tail After Next Eleven
set_option maxHeartbeats 50000000
set_option maxRecDepth 40000
theorem paidLast : Settled ⟨2,4,6,6⟩ lastList :=
  (settle_one (q := ⟨⟨3,5,1,1⟩,⟨3,3,1,3⟩,⟨1,1,3,5⟩,⟨(some ⟨1,1,3,5⟩),none,none⟩⟩) dead1664 (settle_one (q := ⟨⟨3,5,1,1⟩,⟨3,3,1,3⟩,⟨1,1,3,5⟩,⟨(some ⟨1,1,4,4⟩),none,none⟩⟩) dead2095 (settle_one (q := ⟨⟨3,5,1,1⟩,⟨3,3,1,3⟩,⟨1,1,3,5⟩,⟨(some ⟨1,1,5,3⟩),none,none⟩⟩) dead2522 (settle_one (q := ⟨⟨3,5,1,1⟩,⟨3,3,2,2⟩,⟨1,1,3,5⟩,⟨(some ⟨1,1,3,5⟩),none,none⟩⟩) dead1766 (settle_one (q := ⟨⟨3,5,1,1⟩,⟨3,3,2,2⟩,⟨1,1,3,5⟩,⟨(some ⟨1,1,4,4⟩),none,none⟩⟩) dead2178 (settle_one (q := ⟨⟨3,5,1,1⟩,⟨3,3,2,2⟩,⟨1,1,3,5⟩,⟨(some ⟨1,1,5,3⟩),none,none⟩⟩) dead2614 (settle_one (q := ⟨⟨3,5,1,1⟩,⟨3,5,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨1,1,3,5⟩),(some ⟨1,1,3,5⟩),none⟩⟩) dead3258 (settle_one (q := ⟨⟨3,5,1,1⟩,⟨3,5,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨1,1,3,5⟩),(some ⟨1,1,4,4⟩),none⟩⟩) dead2064 (settle_one (q := ⟨⟨3,5,1,1⟩,⟨3,5,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨1,1,3,5⟩),(some ⟨1,1,5,3⟩),(some ⟨1,1,5,3⟩)⟩⟩) dead57 (settle_one (q := ⟨⟨3,5,1,1⟩,⟨3,5,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨1,1,4,4⟩),(some ⟨1,1,3,5⟩),none⟩⟩) dead2895 (settle_one (q := ⟨⟨3,5,1,1⟩,⟨3,5,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨1,1,4,4⟩),(some ⟨1,1,4,4⟩),none⟩⟩) dead2672 (settle_one (q := ⟨⟨3,5,1,1⟩,⟨4,2,2,2⟩,⟨1,1,3,5⟩,⟨(some ⟨1,1,3,5⟩),none,none⟩⟩) dead2145 (settle_one (q := ⟨⟨3,5,1,1⟩,⟨4,4,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨1,1,3,5⟩),(some ⟨1,1,4,4⟩),none⟩⟩) dead1576 (settle_one (q := ⟨⟨3,5,1,1⟩,⟨4,4,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨1,1,3,5⟩),(some ⟨1,1,5,3⟩),none⟩⟩) dead288 (settle_one (q := ⟨⟨3,5,1,1⟩,⟨4,4,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨1,1,4,4⟩),(some ⟨1,1,4,4⟩),none⟩⟩) dead1524 (settle_one (q := ⟨⟨3,5,1,1⟩,⟨4,4,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨1,1,4,4⟩),(some ⟨1,1,5,3⟩),none⟩⟩) dead252 (settle_one (q := ⟨⟨3,5,1,1⟩,⟨4,4,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨1,1,5,3⟩),(some ⟨1,1,3,5⟩),none⟩⟩) dead1515 (settle_one (q := ⟨⟨3,5,1,1⟩,⟨4,4,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨1,1,5,3⟩),(some ⟨1,1,4,4⟩),none⟩⟩) dead1477 (settle_one (q := ⟨⟨3,5,1,1⟩,⟨4,4,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨1,1,5,3⟩),(some ⟨1,1,5,3⟩),none⟩⟩) dead492 (settle_one (q := ⟨⟨3,5,1,1⟩,⟨5,3,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨1,1,3,5⟩),(some ⟨1,1,4,4⟩),none⟩⟩) dead1539 (settle_one (q := ⟨⟨3,5,1,1⟩,⟨5,3,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨1,1,3,5⟩),(some ⟨1,1,5,3⟩),none⟩⟩) dead682 (settle_one (q := ⟨⟨3,5,1,1⟩,⟨5,3,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨1,1,4,4⟩),(some ⟨1,1,5,3⟩),none⟩⟩) dead951 (settle_one (q := ⟨⟨3,5,1,1⟩,⟨5,3,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨1,1,5,3⟩),(some ⟨1,1,3,5⟩),none⟩⟩) dead1103 (settle_one (q := ⟨⟨3,5,1,1⟩,⟨5,3,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨1,1,5,3⟩),(some ⟨1,1,4,4⟩),none⟩⟩) dead1182 (settle_one (q := ⟨⟨3,5,1,1⟩,⟨5,3,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨1,1,5,3⟩),(some ⟨1,1,5,3⟩),none⟩⟩) dead1258 (settle_one (q := ⟨⟨3,5,1,1⟩,⟨3,4,1,2⟩,⟨1,1,5,3⟩,⟨(some ⟨1,2,3,4⟩),none,none⟩⟩) dead2130 (settle_one (q := ⟨⟨3,5,1,1⟩,⟨3,4,1,2⟩,⟨1,1,5,3⟩,⟨(some ⟨1,2,4,3⟩),none,none⟩⟩) dead1802 (settle_one (q := ⟨⟨4,3,1,2⟩,⟨3,5,1,1⟩,⟨1,1,3,5⟩,⟨none,none,none⟩⟩) dead4188 (settle_one (q := ⟨⟨4,4,1,1⟩,⟨3,3,2,2⟩,⟨1,1,3,5⟩,⟨none,none,none⟩⟩) dead5235 settle_nil)))))))))))))))))))))))))))))

end NDCSGeneral.Q3.Fourteen
