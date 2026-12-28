import NDCSGeneral.Q3.AfterRoutes
import NDCSGeneral.Q3.Lack13_0
import NDCSGeneral.Q3.Lack13_1
import NDCSGeneral.Q3.Lack13_2
import NDCSGeneral.Q3.Lack13_3
import NDCSGeneral.Q3.Lack13_4
import NDCSGeneral.Q3.Lack13_5
import NDCSGeneral.Q3.Lack13_6
import NDCSGeneral.Q3.Lack13_7

namespace NDCSGeneral.Q3.After
open Grid Twenty Pure
set_option maxRecDepth 18000
set_option maxHeartbeats 6000000
variable {r u v x : Vec}

theorem bare13 (hv : v ∈ incidences) (k : (u,x) ∈ down13) : ¬Loose ⟨2,4,6,6⟩ u v x := by
  simp only [down13,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at k
  rcases k with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact loose_exclude okLack13_0_0 hv (by simp)
  · exact loose_exclude okLack13_0_1 hv (by simp)
  · exact loose_exclude okLack13_0_2 hv (by simp)
  · exact loose_exclude okLack13_0_3 hv (by simp)
  · exact loose_exclude okLack13_1_0 hv (by simp)
  · exact loose_exclude okLack13_1_1 hv (by simp)
  · exact loose_exclude okLack13_1_2 hv (by simp)
  · exact loose_exclude okLack13_1_3 hv (by simp)
  · exact loose_exclude okLack13_2_0 hv (by simp)
  · exact loose_exclude okLack13_2_1 hv (by simp)
  · exact loose_exclude okLack13_2_2 hv (by simp)
  · exact loose_exclude okLack13_2_3 hv (by simp)
  · exact loose_exclude okLack13_3_0 hv (by simp)
  · exact loose_exclude okLack13_3_1 hv (by simp)
  · exact loose_exclude okLack13_3_2 hv (by simp)
  · exact loose_exclude okLack13_3_3 hv (by simp)
  · exact loose_exclude okLack13_4_0 hv (by simp)
  · exact loose_exclude okLack13_4_1 hv (by simp)
  · exact loose_exclude okLack13_4_2 hv (by simp)
  · exact loose_exclude okLack13_4_3 hv (by simp)
  · exact loose_exclude okLack13_5_0 hv (by simp)
  · exact loose_exclude okLack13_5_1 hv (by simp)
  · exact loose_exclude okLack13_5_2 hv (by simp)
  · exact loose_exclude okLack13_5_3 hv (by simp)
  · exact loose_exclude okLack13_6_0 hv (by simp)
  · exact loose_exclude okLack13_6_1 hv (by simp)
  · exact loose_exclude okLack13_6_2 hv (by simp)
  · exact loose_exclude okLack13_6_3 hv (by simp)
  · exact loose_exclude okLack13_7_0 hv (by simp)

theorem mandatory13 (h : Missing13 ⟨2,4,6,6⟩ u v x) : False := by
  rcases routes2466_13 h with l|l
  · exact bare13 (members h.1).2.1 l h.2.1
  have g := move13 (σ := swap0132) (by simp [rotations]) h
  exact bare13 (members g.1).2.1 l g.2.1

end NDCSGeneral.Q3.After
