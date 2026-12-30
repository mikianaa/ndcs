import NDCSGeneral.Q3.Projection3366_0
import NDCSGeneral.Q3.Projection3366_1
import NDCSGeneral.Q3.Projection3366_2
import NDCSGeneral.Q3.Projection3366_3
import NDCSGeneral.Q3.Projection3366_4
import NDCSGeneral.Q3.Projection3366_5
import NDCSGeneral.Q3.Projection3366_6
import NDCSGeneral.Q3.Projection2466_0
import NDCSGeneral.Q3.Projection2466_1
import NDCSGeneral.Q3.Projection2466_2
import NDCSGeneral.Q3.Projection2466_3
import NDCSGeneral.Q3.Projection2466_4
import NDCSGeneral.Q3.Projection2466_5
import NDCSGeneral.Q3.Projection2466_6

namespace NDCSGeneral.Q3.Ten
open Grid Twenty After
set_option maxHeartbeats 16000000
set_option maxRecDepth 36000

theorem rows3366 {u : Vec} (m : u ∈ incidences) : testRow ⟨3,3,6,6⟩ u (final3366 u) := by
  have e : ∀ t ∈ incidences, t ∈ [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,1,5,3⟩, ⟨1,2,3,4⟩, ⟨1,2,4,3⟩, ⟨1,3,3,3⟩, ⟨2,1,3,4⟩, ⟨2,1,4,3⟩, ⟨2,2,2,4⟩, ⟨2,2,3,3⟩, ⟨2,2,4,2⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨2,4,2,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨3,5,1,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩] := by decide +kernel
  have a := e _ m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at a
  rcases a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact proj33661135
  · exact proj33661144
  · exact proj33661153
  · exact proj33661234
  · exact proj33661243
  · exact proj33661333
  · exact proj33662134
  · exact proj33662143
  · exact proj33662224
  · exact proj33662233
  · exact proj33662242
  · exact proj33662323
  · exact proj33662332
  · exact proj33662422
  · exact proj33663133
  · exact proj33663223
  · exact proj33663232
  · exact proj33663313
  · exact proj33663322
  · exact proj33663331
  · exact proj33663412
  · exact proj33663421
  · exact proj33663511
  · exact proj33664222
  · exact proj33664312
  · exact proj33664321
  · exact proj33664411
  · exact proj33665311

theorem rows2466 {u : Vec} (m : u ∈ incidences) : testRow ⟨2,4,6,6⟩ u (final2466 u) := by
  have e : ∀ t ∈ incidences, t ∈ [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,1,5,3⟩, ⟨1,2,3,4⟩, ⟨1,2,4,3⟩, ⟨1,3,3,3⟩, ⟨2,1,3,4⟩, ⟨2,1,4,3⟩, ⟨2,2,2,4⟩, ⟨2,2,3,3⟩, ⟨2,2,4,2⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨2,4,2,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨3,5,1,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩] := by decide +kernel
  have a := e _ m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at a
  rcases a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact proj24661135
  · exact proj24661144
  · exact proj24661153
  · exact proj24661234
  · exact proj24661243
  · exact proj24661333
  · exact proj24662134
  · exact proj24662143
  · exact proj24662224
  · exact proj24662233
  · exact proj24662242
  · exact proj24662323
  · exact proj24662332
  · exact proj24662422
  · exact proj24663133
  · exact proj24663223
  · exact proj24663232
  · exact proj24663313
  · exact proj24663322
  · exact proj24663331
  · exact proj24663412
  · exact proj24663421
  · exact proj24663511
  · exact proj24664222
  · exact proj24664312
  · exact proj24664321
  · exact proj24664411
  · exact proj24665311

theorem canonical {r u v x : Vec} (two : Eight.Two r) (b : Branch r u v x)
    (none : ∀ σ ∈ rotations, σ v ∉ blocked (σ r) (σ u) (σ x)) :
    representative r u v x := by
  have chk (σ : Vec → Vec) (m : σ ∈ stabilizers r) : eligible (σ r) (σ u) (σ v) (σ x) := by
    obtain ⟨a,d,z⟩ := Eight.listed_all (rotate (subrot m) b)
    exact decide_eq_true ⟨(Classical.em _).symm.imp_right a,
      (Classical.em _).symm.imp_right (fun h => (d h).2),none σ (subrot m),z⟩
  have mem := members b
  obtain ⟨X,m,t⟩ : ∃ X, x ∈ X ∧ testRow r u X := by
    rcases two with rfl|rfl
    · exact ⟨_,finish2466 b,rows2466 mem.1⟩
    exact ⟨_,finish3366 b,rows3366 mem.1⟩
  have any := List.all_eq_true.mp (List.all_eq_true.mp t x m) v mem.2.1
  obtain ⟨σ,l,k⟩ := List.any_eq_true.mp any
  exact ⟨σ,l,by simpa [chk σ l] using k⟩

end NDCSGeneral.Q3.Ten
