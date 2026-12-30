import NDCSGeneral.Q3.Dismiss

namespace NDCSGeneral.Q3.Thirteen
open Eleven
open DP Sieve Three Grid Twenty Pure Tail After Next
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option maxHeartbeats 40000000
set_option maxRecDepth 60000
def certs2_0 : List Claim := [
  ⟨⟨1,1,3,5⟩,⟨4,4,1,1⟩,⟨3,5,1,1⟩,⟨(some ⟨1,1,5,3⟩),(some ⟨1,3,3,3⟩),none⟩⟩,
  ⟨⟨1,1,3,5⟩,⟨4,4,1,1⟩,⟨3,5,1,1⟩,⟨(some ⟨1,1,5,3⟩),(some ⟨2,1,3,4⟩),none⟩⟩,
  ⟨⟨1,1,3,5⟩,⟨4,4,1,1⟩,⟨3,5,1,1⟩,⟨(some ⟨1,1,5,3⟩),(some ⟨2,1,4,3⟩),none⟩⟩,
  ⟨⟨1,1,3,5⟩,⟨4,4,1,1⟩,⟨3,5,1,1⟩,⟨(some ⟨1,1,5,3⟩),(some ⟨2,2,3,3⟩),none⟩⟩,
  ⟨⟨1,1,3,5⟩,⟨4,4,1,1⟩,⟨3,5,1,1⟩,⟨(some ⟨1,1,5,3⟩),(some ⟨2,2,4,2⟩),none⟩⟩,
  ⟨⟨1,1,3,5⟩,⟨4,4,1,1⟩,⟨3,5,1,1⟩,⟨(some ⟨1,1,5,3⟩),(some ⟨2,3,3,2⟩),none⟩⟩,
  ⟨⟨1,1,3,5⟩,⟨4,4,1,1⟩,⟨3,5,1,1⟩,⟨(some ⟨1,1,5,3⟩),(some ⟨3,1,3,3⟩),none⟩⟩,
  ⟨⟨1,1,3,5⟩,⟨4,4,1,1⟩,⟨3,5,1,1⟩,⟨(some ⟨1,1,5,3⟩),(some ⟨3,2,2,3⟩),none⟩⟩,
  ⟨⟨1,1,3,5⟩,⟨4,4,1,1⟩,⟨3,5,1,1⟩,⟨(some ⟨1,1,5,3⟩),(some ⟨3,2,3,2⟩),none⟩⟩,
  ⟨⟨1,1,3,5⟩,⟨1,2,3,4⟩,⟨4,4,1,1⟩,⟨none,none,none⟩⟩,
  ⟨⟨1,1,3,5⟩,⟨4,2,2,2⟩,⟨4,4,1,1⟩,⟨(some ⟨1,1,3,5⟩),none,none⟩⟩,
  ⟨⟨1,1,3,5⟩,⟨4,2,2,2⟩,⟨4,4,1,1⟩,⟨(some ⟨1,1,4,4⟩),none,none⟩⟩,
  ⟨⟨1,1,3,5⟩,⟨4,2,2,2⟩,⟨4,4,1,1⟩,⟨(some ⟨1,1,5,3⟩),none,none⟩⟩,
  ⟨⟨1,1,3,5⟩,⟨4,2,2,2⟩,⟨4,4,1,1⟩,⟨(some ⟨3,5,1,1⟩),none,none⟩⟩,
  ⟨⟨1,1,3,5⟩,⟨4,2,2,2⟩,⟨4,4,1,1⟩,⟨(some ⟨4,4,1,1⟩),none,none⟩⟩,
  ⟨⟨1,1,3,5⟩,⟨4,2,2,2⟩,⟨4,4,1,1⟩,⟨(some ⟨5,3,1,1⟩),none,none⟩⟩,
  ⟨⟨3,5,1,1⟩,⟨3,5,1,1⟩,⟨1,2,3,4⟩,⟨none,none,none⟩⟩,
  ⟨⟨3,5,1,1⟩,⟨3,5,1,1⟩,⟨2,1,3,4⟩,⟨none,none,none⟩⟩,
  ⟨⟨3,5,1,1⟩,⟨3,5,1,1⟩,⟨2,2,2,4⟩,⟨none,none,none⟩⟩]
theorem in_certs2_0 : certs2_0.all inside := by decide +kernel

end NDCSGeneral.Q3.Thirteen
