import NDCSGeneral.Q3.AfterRoutes
import NDCSGeneral.Q3.Lack11_0
import NDCSGeneral.Q3.Lack11_1
import NDCSGeneral.Q3.Lack11_2
import NDCSGeneral.Q3.Lack11_3
import NDCSGeneral.Q3.Lack11_4
import NDCSGeneral.Q3.Lack11_5
import NDCSGeneral.Q3.Lack11_6
import NDCSGeneral.Q3.Lack11_7

namespace NDCSGeneral.Q3.After
open Grid Twenty Pure
set_option maxRecDepth 18000
set_option maxHeartbeats 6000000
variable {r u v x : Vec}

theorem bare11 (hv : v ∈ incidences) (k : (u,x) ∈ down11) : ¬Loose ⟨2,4,6,6⟩ u v x := by
  simp only [down11,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at k
  rcases k with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact loose_exclude okLack11_0_0 hv (by simp)
  · exact loose_exclude okLack11_0_1 hv (by simp)
  · exact loose_exclude okLack11_0_2 hv (by simp)
  · exact loose_exclude okLack11_0_3 hv (by simp)
  · exact loose_exclude okLack11_1_0 hv (by simp)
  · exact loose_exclude okLack11_1_1 hv (by simp)
  · exact loose_exclude okLack11_1_2 hv (by simp)
  · exact loose_exclude okLack11_1_3 hv (by simp)
  · exact loose_exclude okLack11_2_0 hv (by simp)
  · exact loose_exclude okLack11_2_1 hv (by simp)
  · exact loose_exclude okLack11_2_2 hv (by simp)
  · exact loose_exclude okLack11_2_3 hv (by simp)
  · exact loose_exclude okLack11_3_0 hv (by simp)
  · exact loose_exclude okLack11_3_1 hv (by simp)
  · exact loose_exclude okLack11_3_2 hv (by simp)
  · exact loose_exclude okLack11_3_3 hv (by simp)
  · exact loose_exclude okLack11_4_0 hv (by simp)
  · exact loose_exclude okLack11_4_1 hv (by simp)
  · exact loose_exclude okLack11_4_2 hv (by simp)
  · exact loose_exclude okLack11_4_3 hv (by simp)
  · exact loose_exclude okLack11_5_0 hv (by simp)
  · exact loose_exclude okLack11_5_1 hv (by simp)
  · exact loose_exclude okLack11_5_2 hv (by simp)
  · exact loose_exclude okLack11_5_3 hv (by simp)
  · exact loose_exclude okLack11_6_0 hv (by simp)
  · exact loose_exclude okLack11_6_1 hv (by simp)
  · exact loose_exclude okLack11_6_2 hv (by simp)
  · exact loose_exclude okLack11_6_3 hv (by simp)
  · exact loose_exclude okLack11_7_0 hv (by simp)
  · exact loose_exclude okLack11_7_1 hv (by simp)
  · exact loose_exclude okLack11_7_2 hv (by simp)

theorem mandatory11 (h : Missing11 ⟨2,4,6,6⟩ u v x) : False := by
  rcases routes2466_11 h with l|l
  · exact bare11 (members h.1).2.1 l h.2.1
  have g := move11 (σ := swap0132) (by simp [rotations]) h
  exact bare11 (members g.1).2.1 l g.2.1

end NDCSGeneral.Q3.After
