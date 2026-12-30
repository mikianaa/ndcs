import NDCSGeneral.Q3.AfterEmpty
import NDCSGeneral.Q3.Empty77_0
import NDCSGeneral.Q3.Empty77_1
import NDCSGeneral.Q3.Empty77_2
import NDCSGeneral.Q3.Empty77_3

namespace NDCSGeneral.Q3.After
open Grid Twenty Pure
set_option maxRecDepth 18000
set_option maxHeartbeats 6000000
variable {r u v x : Vec}

theorem bare77 (k : (u,x) ∈ zeroCases) : ¬Loose ⟨2,4,6,6⟩ u zeroW x := by
  simp only [zeroCases,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at k
  rcases k with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact loose_exclude okEmpty77_0_0 (by simp [zeroW]) (by simp)
  · exact loose_exclude okEmpty77_0_1 (by simp [zeroW]) (by simp)
  · exact loose_exclude okEmpty77_0_2 (by simp [zeroW]) (by simp)
  · exact loose_exclude okEmpty77_0_3 (by simp [zeroW]) (by simp)
  · exact loose_exclude okEmpty77_1_0 (by simp [zeroW]) (by simp)
  · exact loose_exclude okEmpty77_1_1 (by simp [zeroW]) (by simp)
  · exact loose_exclude okEmpty77_1_2 (by simp [zeroW]) (by simp)
  · exact loose_exclude okEmpty77_1_3 (by simp [zeroW]) (by simp)
  · exact loose_exclude okEmpty77_2_0 (by simp [zeroW]) (by simp)
  · exact loose_exclude okEmpty77_2_1 (by simp [zeroW]) (by simp)
  · exact loose_exclude okEmpty77_2_2 (by simp [zeroW]) (by simp)
  · exact loose_exclude okEmpty77_2_3 (by simp [zeroW]) (by simp)
  · exact loose_exclude okEmpty77_3_0 (by simp [zeroW]) (by simp)
  · exact loose_exclude okEmpty77_3_1 (by simp [zeroW]) (by simp)
  · exact loose_exclude okEmpty77_3_2 (by simp [zeroW]) (by simp)

theorem need77 (h : Empty77 ⟨2,4,6,6⟩ u x) : False := by
  rcases zeroCases2466 h with l|l
  · exact bare77 l h.1
  exact bare77 l (empty_rotate (σ := swap0132) (by simp [rotations]) h).1

end NDCSGeneral.Q3.After
