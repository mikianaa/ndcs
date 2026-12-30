import NDCSGeneral.Q3.Pass14.Shared

namespace NDCSGeneral.Q3.Fourteen
open DP Sieve Three Grid Twenty Pure Tail After Next Eleven
set_option maxHeartbeats 50000000
set_option maxRecDepth 40000
theorem permitted8304 : good (four ⟨20,20,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by
  unfold good
  simp only [List.mem_cons,List.not_mem_nil,or_false,first]
  rintro e (rfl|rfl|rfl|rfl) p (rfl|rfl|rfl|rfl) <;> decide +kernel
theorem room8304 : safe ⟨2,4,6,6⟩ ⟨5,3,1,1⟩ ⟨200000,180200,161975,136334⟩ (four ⟨20,20,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by decide +kernel
def rates8304_0 : Prices := [(⟨3,4,1,2⟩,122345489124975307893190106250), (⟨4,3,1,2⟩,122443388544734669187349651875)]
theorem ratesOK8304_0 : rates8304_0.all (checkLate ⟨2,4,6,6⟩ ⟨5,3,1,1⟩ ⟨200000,180200,161975,136334⟩ (four ⟨20,20,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) := by decide +kernel
def rates8304 := rates8304_0
def bundle8304_0 : List Claim := [
⟨⟨5,3,1,1⟩,⟨3,4,1,2⟩,⟨1,1,5,3⟩,⟨none,none,none⟩⟩,
⟨⟨5,3,1,1⟩,⟨4,3,1,2⟩,⟨1,1,5,3⟩,⟨none,none,none⟩⟩]
theorem bundleOK8304_0 : bundle8304_0.all (checkOne ⟨2,4,6,6⟩ ⟨5,3,1,1⟩ ⟨200000,180200,161975,136334⟩ (four ⟨20,20,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) rates8304) := by decide +kernel
def bundle8304 := bundle8304_0

end NDCSGeneral.Q3.Fourteen
