import NDCSGeneral.Q3.AfterPerm
import NDCSGeneral.Q3.Batch34561135
import NDCSGeneral.Q3.Batch34561144
import NDCSGeneral.Q3.Batch34561153
import NDCSGeneral.Q3.Batch34561243
import NDCSGeneral.Q3.Batch34561333
import NDCSGeneral.Q3.Batch34562143
import NDCSGeneral.Q3.Batch34562224
import NDCSGeneral.Q3.Batch34562242
import NDCSGeneral.Q3.Batch34562323
import NDCSGeneral.Q3.Batch34562332
import NDCSGeneral.Q3.Batch34562422
import NDCSGeneral.Q3.Batch34563223
import NDCSGeneral.Q3.Batch34563232
import NDCSGeneral.Q3.Batch34563313
import NDCSGeneral.Q3.Batch34563322
import NDCSGeneral.Q3.Batch34563331
import NDCSGeneral.Q3.Batch34563412
import NDCSGeneral.Q3.Batch34563421
import NDCSGeneral.Q3.Batch34563511
import NDCSGeneral.Q3.Batch34564222
import NDCSGeneral.Q3.Batch34564312
import NDCSGeneral.Q3.Batch34564321
import NDCSGeneral.Q3.Batch34564411
import NDCSGeneral.Q3.Batch34565311

namespace NDCSGeneral.Q3.After
open Grid Twenty Pure
set_option maxRecDepth 18000
set_option maxHeartbeats 6000000
variable {r u v x : Vec}

theorem admits34561135 (h : Branch ⟨3,4,5,6⟩ ⟨1,1,3,5⟩ v x) : False := by
  have cx := (members h).2.2
  have e : ∀ z ∈ incidences, z ∈ [⟨1,2,3,4⟩, ⟨1,2,4,3⟩, ⟨1,3,3,3⟩, ⟨2,1,3,4⟩, ⟨2,1,4,3⟩, ⟨2,2,2,4⟩, ⟨2,2,3,3⟩, ⟨2,2,4,2⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨2,4,2,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩] ∨ z ∈ [⟨1,1,3,5⟩] ∨ z ∈ [⟨1,1,4,4⟩] ∨ z ∈ [⟨1,1,5,3⟩] ∨ z ∈ [⟨3,5,1,1⟩] ∨ z ∈ [⟨5,3,1,1⟩] := by decide +kernel
  rcases e _ cx with p0|p1|p2|p3|p4|p5
  · exact False.elim (exclude ok34561135_0 (members h).2.1 p0 h)
  · exact False.elim (exclude ok34561135_1 (members h).2.1 p1 h)
  · exact False.elim (exclude ok34561135_2 (members h).2.1 p2 h)
  · exact False.elim (exclude ok34561135_3 (members h).2.1 p3 h)
  · exact False.elim (exclude ok34561135_4 (members h).2.1 p4 h)
  · exact False.elim (exclude ok34561135_5 (members h).2.1 p5 h)

theorem admits34561144 (h : Branch ⟨3,4,5,6⟩ ⟨1,1,4,4⟩ v x) : False := by
  have cx := (members h).2.2
  have e : ∀ z ∈ incidences, z ∈ [⟨1,1,4,4⟩, ⟨1,1,5,3⟩, ⟨1,2,3,4⟩, ⟨1,2,4,3⟩, ⟨1,3,3,3⟩, ⟨2,1,3,4⟩, ⟨2,1,4,3⟩, ⟨2,2,2,4⟩, ⟨2,2,3,3⟩, ⟨2,2,4,2⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨2,4,2,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩] ∨ z ∈ [⟨1,1,3,5⟩] ∨ z ∈ [⟨3,5,1,1⟩] := by decide +kernel
  rcases e _ cx with p0|p1|p2
  · exact False.elim (exclude ok34561144_0 (members h).2.1 p0 h)
  · exact False.elim (exclude ok34561144_1 (members h).2.1 p1 h)
  · exact False.elim (exclude ok34561144_2 (members h).2.1 p2 h)

theorem admits34561153 (h : Branch ⟨3,4,5,6⟩ ⟨1,1,5,3⟩ v x) : False := by
  have cx := (members h).2.2
  have e : ∀ z ∈ incidences, z ∈ [⟨1,2,3,4⟩, ⟨1,2,4,3⟩, ⟨1,3,3,3⟩, ⟨2,1,3,4⟩, ⟨2,1,4,3⟩, ⟨2,2,2,4⟩, ⟨2,2,3,3⟩, ⟨2,2,4,2⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨2,4,2,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩] ∨ z ∈ [⟨3,5,1,1⟩, ⟨4,4,1,1⟩] ∨ z ∈ [⟨1,1,3,5⟩] ∨ z ∈ [⟨1,1,4,4⟩] ∨ z ∈ [⟨1,1,5,3⟩] ∨ z ∈ [⟨5,3,1,1⟩] := by decide +kernel
  rcases e _ cx with p0|p1|p2|p3|p4|p5
  · exact False.elim (exclude ok34561153_0 (members h).2.1 p0 h)
  · exact False.elim (exclude ok34561153_1 (members h).2.1 p1 h)
  · exact False.elim (exclude ok34561153_2 (members h).2.1 p2 h)
  · exact False.elim (exclude ok34561153_3 (members h).2.1 p3 h)
  · exact False.elim (exclude ok34561153_4 (members h).2.1 p4 h)
  · exact False.elim (exclude ok34561153_5 (members h).2.1 p5 h)

theorem admits34561243 (h : Branch ⟨3,4,5,6⟩ ⟨1,2,4,3⟩ v x) : False := by
  have cx := (members h).2.2
  have e : ∀ z ∈ incidences, z ∈ [⟨1,1,4,4⟩, ⟨1,1,5,3⟩, ⟨1,2,3,4⟩, ⟨1,2,4,3⟩, ⟨1,3,3,3⟩, ⟨2,1,3,4⟩, ⟨2,1,4,3⟩, ⟨2,2,2,4⟩, ⟨2,2,3,3⟩, ⟨2,2,4,2⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨2,4,2,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨3,5,1,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩] ∨ z ∈ [⟨1,1,3,5⟩] ∨ z ∈ [⟨5,3,1,1⟩] := by decide +kernel
  rcases e _ cx with p0|p1|p2
  · exact False.elim (exclude ok34561243_0 (members h).2.1 p0 h)
  · exact False.elim (exclude ok34561243_1 (members h).2.1 p1 h)
  · exact False.elim (exclude ok34561243_2 (members h).2.1 p2 h)

theorem admits34561333 (h : Branch ⟨3,4,5,6⟩ ⟨1,3,3,3⟩ v x) : False := by
  have cx := (members h).2.2
  have e : ∀ z ∈ incidences, z ∈ [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,1,5,3⟩, ⟨1,2,3,4⟩, ⟨1,2,4,3⟩, ⟨1,3,3,3⟩, ⟨2,1,3,4⟩, ⟨2,1,4,3⟩, ⟨2,2,2,4⟩, ⟨2,2,3,3⟩, ⟨2,2,4,2⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨2,4,2,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩] ∨ z ∈ [⟨3,5,1,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩] := by decide +kernel
  rcases e _ cx with p0|p1
  · exact False.elim (exclude ok34561333_0 (members h).2.1 p0 h)
  · exact False.elim (exclude ok34561333_1 (members h).2.1 p1 h)

theorem admits34562143 (h : Branch ⟨3,4,5,6⟩ ⟨2,1,4,3⟩ v x) : False := by
  have cx := (members h).2.2
  have e : ∀ z ∈ incidences, z ∈ [⟨1,1,4,4⟩, ⟨1,1,5,3⟩, ⟨1,2,3,4⟩, ⟨1,2,4,3⟩, ⟨1,3,3,3⟩, ⟨2,1,3,4⟩, ⟨2,1,4,3⟩, ⟨2,2,2,4⟩, ⟨2,2,3,3⟩, ⟨2,2,4,2⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨2,4,2,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩] ∨ z ∈ [⟨1,1,3,5⟩] ∨ z ∈ [⟨3,5,1,1⟩] := by decide +kernel
  rcases e _ cx with p0|p1|p2
  · exact False.elim (exclude ok34562143_0 (members h).2.1 p0 h)
  · exact False.elim (exclude ok34562143_1 (members h).2.1 p1 h)
  · exact False.elim (exclude ok34562143_2 (members h).2.1 p2 h)

theorem admits34562224 (h : Branch ⟨3,4,5,6⟩ ⟨2,2,2,4⟩ v x) : False := by
  have cx := (members h).2.2
  have e : ∀ z ∈ incidences, z ∈ [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,2,3,4⟩, ⟨1,2,4,3⟩, ⟨1,3,3,3⟩, ⟨2,1,3,4⟩, ⟨2,1,4,3⟩, ⟨2,2,2,4⟩, ⟨2,2,3,3⟩, ⟨2,2,4,2⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨2,4,2,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩] ∨ z ∈ [⟨1,1,5,3⟩] ∨ z ∈ [⟨3,5,1,1⟩] := by decide +kernel
  rcases e _ cx with p0|p1|p2
  · exact False.elim (exclude ok34562224_0 (members h).2.1 p0 h)
  · exact False.elim (exclude ok34562224_1 (members h).2.1 p1 h)
  · exact False.elim (exclude ok34562224_2 (members h).2.1 p2 h)

theorem admits34562242 (h : Branch ⟨3,4,5,6⟩ ⟨2,2,4,2⟩ v x) : False := by
  have cx := (members h).2.2
  have e : ∀ z ∈ incidences, z ∈ [⟨1,1,4,4⟩, ⟨1,1,5,3⟩, ⟨1,2,3,4⟩, ⟨1,2,4,3⟩, ⟨1,3,3,3⟩, ⟨2,1,3,4⟩, ⟨2,1,4,3⟩, ⟨2,2,2,4⟩, ⟨2,2,3,3⟩, ⟨2,2,4,2⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨2,4,2,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩] ∨ z ∈ [⟨1,1,3,5⟩] ∨ z ∈ [⟨3,5,1,1⟩] := by decide +kernel
  rcases e _ cx with p0|p1|p2
  · exact False.elim (exclude ok34562242_0 (members h).2.1 p0 h)
  · exact False.elim (exclude ok34562242_1 (members h).2.1 p1 h)
  · exact False.elim (exclude ok34562242_2 (members h).2.1 p2 h)

theorem admits34562323 (h : Branch ⟨3,4,5,6⟩ ⟨2,3,2,3⟩ v x) : False := by
  have cx := (members h).2.2
  have e : ∀ z ∈ incidences, z ∈ [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,1,5,3⟩, ⟨1,2,3,4⟩, ⟨1,2,4,3⟩, ⟨1,3,3,3⟩, ⟨2,1,3,4⟩, ⟨2,1,4,3⟩, ⟨2,2,2,4⟩, ⟨2,2,3,3⟩, ⟨2,2,4,2⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨2,4,2,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩] ∨ z ∈ [⟨3,5,1,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩] := by decide +kernel
  rcases e _ cx with p0|p1
  · exact False.elim (exclude ok34562323_0 (members h).2.1 p0 h)
  · exact False.elim (exclude ok34562323_1 (members h).2.1 p1 h)

theorem admits34562332 (h : Branch ⟨3,4,5,6⟩ ⟨2,3,3,2⟩ v x) : False := by
  have cx := (members h).2.2
  have e : ∀ z ∈ incidences, z ∈ [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,1,5,3⟩, ⟨1,2,3,4⟩, ⟨1,2,4,3⟩, ⟨1,3,3,3⟩, ⟨2,1,3,4⟩, ⟨2,1,4,3⟩, ⟨2,2,2,4⟩, ⟨2,2,3,3⟩, ⟨2,2,4,2⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨2,4,2,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩] ∨ z ∈ [⟨3,5,1,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩] := by decide +kernel
  rcases e _ cx with p0|p1
  · exact False.elim (exclude ok34562332_0 (members h).2.1 p0 h)
  · exact False.elim (exclude ok34562332_1 (members h).2.1 p1 h)

theorem admits34562422 (h : Branch ⟨3,4,5,6⟩ ⟨2,4,2,2⟩ v x) : False := by
  have cx := (members h).2.2
  have e : ∀ z ∈ incidences, z ∈ [⟨1,2,3,4⟩, ⟨1,2,4,3⟩, ⟨1,3,3,3⟩, ⟨2,1,3,4⟩, ⟨2,1,4,3⟩, ⟨2,2,2,4⟩, ⟨2,2,3,3⟩, ⟨2,2,4,2⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨2,4,2,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩] ∨ z ∈ [⟨1,1,4,4⟩, ⟨1,1,5,3⟩] ∨ z ∈ [⟨3,5,1,1⟩, ⟨4,4,1,1⟩] ∨ z ∈ [⟨1,1,3,5⟩] ∨ z ∈ [⟨5,3,1,1⟩] := by decide +kernel
  rcases e _ cx with p0|p1|p2|p3|p4
  · exact False.elim (exclude ok34562422_0 (members h).2.1 p0 h)
  · exact False.elim (exclude ok34562422_1 (members h).2.1 p1 h)
  · exact False.elim (exclude ok34562422_2 (members h).2.1 p2 h)
  · exact False.elim (exclude ok34562422_3 (members h).2.1 p3 h)
  · exact False.elim (exclude ok34562422_4 (members h).2.1 p4 h)

theorem admits34563223 (h : Branch ⟨3,4,5,6⟩ ⟨3,2,2,3⟩ v x) : False := by
  have cx := (members h).2.2
  have e : ∀ z ∈ incidences, z ∈ [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,2,3,4⟩, ⟨1,2,4,3⟩, ⟨1,3,3,3⟩, ⟨2,1,3,4⟩, ⟨2,1,4,3⟩, ⟨2,2,2,4⟩, ⟨2,2,3,3⟩, ⟨2,2,4,2⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨2,4,2,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩] ∨ z ∈ [⟨1,1,5,3⟩] ∨ z ∈ [⟨3,5,1,1⟩] := by decide +kernel
  rcases e _ cx with p0|p1|p2
  · exact False.elim (exclude ok34563223_0 (members h).2.1 p0 h)
  · exact False.elim (exclude ok34563223_1 (members h).2.1 p1 h)
  · exact False.elim (exclude ok34563223_2 (members h).2.1 p2 h)

theorem admits34563232 (h : Branch ⟨3,4,5,6⟩ ⟨3,2,3,2⟩ v x) : False := by
  have cx := (members h).2.2
  have e : ∀ z ∈ incidences, z ∈ [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,2,3,4⟩, ⟨1,2,4,3⟩, ⟨1,3,3,3⟩, ⟨2,1,3,4⟩, ⟨2,1,4,3⟩, ⟨2,2,2,4⟩, ⟨2,2,3,3⟩, ⟨2,2,4,2⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨2,4,2,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩] ∨ z ∈ [⟨1,1,5,3⟩] ∨ z ∈ [⟨3,5,1,1⟩] := by decide +kernel
  rcases e _ cx with p0|p1|p2
  · exact False.elim (exclude ok34563232_0 (members h).2.1 p0 h)
  · exact False.elim (exclude ok34563232_1 (members h).2.1 p1 h)
  · exact False.elim (exclude ok34563232_2 (members h).2.1 p2 h)

theorem admits34563313 (h : Branch ⟨3,4,5,6⟩ ⟨3,3,1,3⟩ v x) : False := by
  have cx := (members h).2.2
  have e : ∀ z ∈ incidences, z ∈ [⟨1,2,3,4⟩, ⟨1,2,4,3⟩, ⟨1,3,3,3⟩, ⟨2,1,3,4⟩, ⟨2,1,4,3⟩, ⟨2,2,2,4⟩, ⟨2,2,3,3⟩, ⟨2,2,4,2⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨2,4,2,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨3,5,1,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩] ∨ z ∈ [⟨1,1,3,5⟩] ∨ z ∈ [⟨1,1,4,4⟩] ∨ z ∈ [⟨1,1,5,3⟩] := by decide +kernel
  rcases e _ cx with p0|p1|p2|p3
  · exact False.elim (exclude ok34563313_0 (members h).2.1 p0 h)
  · exact False.elim (exclude ok34563313_1 (members h).2.1 p1 h)
  · exact False.elim (exclude ok34563313_2 (members h).2.1 p2 h)
  · exact False.elim (exclude ok34563313_3 (members h).2.1 p3 h)

theorem admits34563322 (h : Branch ⟨3,4,5,6⟩ ⟨3,3,2,2⟩ v x) : False := by
  have cx := (members h).2.2
  have e : ∀ z ∈ incidences, z ∈ [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,1,5,3⟩, ⟨1,2,3,4⟩, ⟨1,2,4,3⟩, ⟨1,3,3,3⟩, ⟨2,1,3,4⟩, ⟨2,1,4,3⟩, ⟨2,2,2,4⟩, ⟨2,2,3,3⟩, ⟨2,2,4,2⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨2,4,2,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩] ∨ z ∈ [⟨3,5,1,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩] := by decide +kernel
  rcases e _ cx with p0|p1
  · exact False.elim (exclude ok34563322_0 (members h).2.1 p0 h)
  · exact False.elim (exclude ok34563322_1 (members h).2.1 p1 h)

theorem admits34563331 (h : Branch ⟨3,4,5,6⟩ ⟨3,3,3,1⟩ v x) : False := by
  have cx := (members h).2.2
  have e : ∀ z ∈ incidences, z ∈ [⟨1,2,3,4⟩, ⟨1,2,4,3⟩, ⟨1,3,3,3⟩, ⟨2,1,3,4⟩, ⟨2,1,4,3⟩, ⟨2,2,2,4⟩, ⟨2,2,3,3⟩, ⟨2,2,4,2⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨2,4,2,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩] ∨ z ∈ [⟨1,1,3,5⟩] ∨ z ∈ [⟨1,1,4,4⟩] ∨ z ∈ [⟨1,1,5,3⟩] ∨ z ∈ [⟨3,5,1,1⟩] := by decide +kernel
  rcases e _ cx with p0|p1|p2|p3|p4
  · exact False.elim (exclude ok34563331_0 (members h).2.1 p0 h)
  · exact False.elim (exclude ok34563331_1 (members h).2.1 p1 h)
  · exact False.elim (exclude ok34563331_2 (members h).2.1 p2 h)
  · exact False.elim (exclude ok34563331_3 (members h).2.1 p3 h)
  · exact False.elim (exclude ok34563331_4 (members h).2.1 p4 h)

theorem admits34563412 (h : Branch ⟨3,4,5,6⟩ ⟨3,4,1,2⟩ v x) : False := by
  have cx := (members h).2.2
  have e : ∀ z ∈ incidences, z ∈ [⟨1,2,3,4⟩, ⟨1,2,4,3⟩, ⟨1,3,3,3⟩, ⟨2,1,3,4⟩, ⟨2,1,4,3⟩, ⟨2,2,2,4⟩, ⟨2,2,3,3⟩, ⟨2,2,4,2⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨2,4,2,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩] ∨ z ∈ [⟨3,5,1,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩] ∨ z ∈ [⟨1,1,3,5⟩] ∨ z ∈ [⟨1,1,4,4⟩] ∨ z ∈ [⟨1,1,5,3⟩] := by decide +kernel
  rcases e _ cx with p0|p1|p2|p3|p4
  · exact False.elim (exclude ok34563412_0 (members h).2.1 p0 h)
  · exact False.elim (exclude ok34563412_1 (members h).2.1 p1 h)
  · exact False.elim (exclude ok34563412_2 (members h).2.1 p2 h)
  · exact False.elim (exclude ok34563412_3 (members h).2.1 p3 h)
  · exact False.elim (exclude ok34563412_4 (members h).2.1 p4 h)

theorem admits34563421 (h : Branch ⟨3,4,5,6⟩ ⟨3,4,2,1⟩ v x) : False := by
  have cx := (members h).2.2
  have e : ∀ z ∈ incidences, z ∈ [⟨1,2,3,4⟩, ⟨1,2,4,3⟩, ⟨1,3,3,3⟩, ⟨2,1,3,4⟩, ⟨2,1,4,3⟩, ⟨2,2,2,4⟩, ⟨2,2,3,3⟩, ⟨2,2,4,2⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨2,4,2,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩] ∨ z ∈ [⟨3,5,1,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩] ∨ z ∈ [⟨1,1,3,5⟩, ⟨1,1,4,4⟩] ∨ z ∈ [⟨1,1,5,3⟩] := by decide +kernel
  rcases e _ cx with p0|p1|p2|p3
  · exact False.elim (exclude ok34563421_0 (members h).2.1 p0 h)
  · exact False.elim (exclude ok34563421_1 (members h).2.1 p1 h)
  · exact False.elim (exclude ok34563421_2 (members h).2.1 p2 h)
  · exact False.elim (exclude ok34563421_3 (members h).2.1 p3 h)

theorem admits34563511 (h : Branch ⟨3,4,5,6⟩ ⟨3,5,1,1⟩ v x) : False := by
  have cx := (members h).2.2
  have e : ∀ z ∈ incidences, z ∈ [⟨1,2,3,4⟩, ⟨1,2,4,3⟩, ⟨1,3,3,3⟩, ⟨2,1,4,3⟩, ⟨2,2,2,4⟩, ⟨2,2,3,3⟩, ⟨2,2,4,2⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨2,4,2,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩] ∨ z ∈ [⟨1,1,4,4⟩, ⟨1,1,5,3⟩, ⟨2,1,3,4⟩] ∨ z ∈ [⟨4,4,1,1⟩, ⟨5,3,1,1⟩] ∨ z ∈ [⟨1,1,3,5⟩] ∨ z ∈ [⟨3,5,1,1⟩] := by decide +kernel
  rcases e _ cx with p0|p1|p2|p3|p4
  · exact False.elim (exclude ok34563511_0 (members h).2.1 p0 h)
  · exact False.elim (exclude ok34563511_1 (members h).2.1 p1 h)
  · exact False.elim (exclude ok34563511_2 (members h).2.1 p2 h)
  · exact False.elim (exclude ok34563511_3 (members h).2.1 p3 h)
  · exact False.elim (exclude ok34563511_4 (members h).2.1 p4 h)

theorem admits34564222 (h : Branch ⟨3,4,5,6⟩ ⟨4,2,2,2⟩ v x) : False := by
  have cx := (members h).2.2
  have e : ∀ z ∈ incidences, z ∈ [⟨1,2,3,4⟩, ⟨1,2,4,3⟩, ⟨1,3,3,3⟩, ⟨2,1,3,4⟩, ⟨2,1,4,3⟩, ⟨2,2,2,4⟩, ⟨2,2,3,3⟩, ⟨2,2,4,2⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨2,4,2,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨3,5,1,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩] ∨ z ∈ [⟨1,1,3,5⟩] ∨ z ∈ [⟨1,1,4,4⟩] ∨ z ∈ [⟨1,1,5,3⟩] := by decide +kernel
  rcases e _ cx with p0|p1|p2|p3
  · exact False.elim (exclude ok34564222_0 (members h).2.1 p0 h)
  · exact False.elim (exclude ok34564222_1 (members h).2.1 p1 h)
  · exact False.elim (exclude ok34564222_2 (members h).2.1 p2 h)
  · exact False.elim (exclude ok34564222_3 (members h).2.1 p3 h)

theorem admits34564312 (h : Branch ⟨3,4,5,6⟩ ⟨4,3,1,2⟩ v x) : False := by
  have cx := (members h).2.2
  have e : ∀ z ∈ incidences, z ∈ [⟨1,2,3,4⟩, ⟨1,2,4,3⟩, ⟨1,3,3,3⟩, ⟨2,1,3,4⟩, ⟨2,1,4,3⟩, ⟨2,2,2,4⟩, ⟨2,2,3,3⟩, ⟨2,2,4,2⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨2,4,2,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨5,3,1,1⟩] ∨ z ∈ [⟨3,5,1,1⟩, ⟨4,4,1,1⟩] ∨ z ∈ [⟨1,1,3,5⟩] ∨ z ∈ [⟨1,1,4,4⟩] ∨ z ∈ [⟨1,1,5,3⟩] := by decide +kernel
  rcases e _ cx with p0|p1|p2|p3|p4
  · exact False.elim (exclude ok34564312_0 (members h).2.1 p0 h)
  · exact False.elim (exclude ok34564312_1 (members h).2.1 p1 h)
  · exact False.elim (exclude ok34564312_2 (members h).2.1 p2 h)
  · exact False.elim (exclude ok34564312_3 (members h).2.1 p3 h)
  · exact False.elim (exclude ok34564312_4 (members h).2.1 p4 h)

theorem admits34564321 (h : Branch ⟨3,4,5,6⟩ ⟨4,3,2,1⟩ v x) : False := by
  have cx := (members h).2.2
  have e : ∀ z ∈ incidences, z ∈ [⟨1,2,3,4⟩, ⟨1,2,4,3⟩, ⟨1,3,3,3⟩, ⟨2,1,3,4⟩, ⟨2,1,4,3⟩, ⟨2,2,2,4⟩, ⟨2,2,3,3⟩, ⟨2,2,4,2⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨2,4,2,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨5,3,1,1⟩] ∨ z ∈ [⟨1,1,3,5⟩, ⟨1,1,4,4⟩] ∨ z ∈ [⟨1,1,5,3⟩] ∨ z ∈ [⟨4,4,1,1⟩] ∨ z ∈ [⟨3,5,1,1⟩] := by decide +kernel
  rcases e _ cx with p0|p1|p2|p3|p4
  · exact False.elim (exclude ok34564321_0 (members h).2.1 p0 h)
  · exact False.elim (exclude ok34564321_1 (members h).2.1 p1 h)
  · exact False.elim (exclude ok34564321_2 (members h).2.1 p2 h)
  · exact False.elim (exclude ok34564321_3 (members h).2.1 p3 h)
  · exact False.elim (exclude ok34564321_4 (members h).2.1 p4 h)

theorem admits34564411 (h : Branch ⟨3,4,5,6⟩ ⟨4,4,1,1⟩ v x) : False := by
  have cx := (members h).2.2
  have e : ∀ z ∈ incidences, z ∈ [⟨1,3,3,3⟩, ⟨2,1,4,3⟩, ⟨2,2,2,4⟩, ⟨2,2,3,3⟩, ⟨2,2,4,2⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨2,4,2,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩] ∨ z ∈ [⟨1,1,4,4⟩, ⟨1,2,3,4⟩, ⟨1,2,4,3⟩, ⟨2,1,3,4⟩] ∨ z ∈ [⟨3,5,1,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩] ∨ z ∈ [⟨1,1,3,5⟩] ∨ z ∈ [⟨1,1,5,3⟩] := by decide +kernel
  rcases e _ cx with p0|p1|p2|p3|p4
  · exact False.elim (exclude ok34564411_0 (members h).2.1 p0 h)
  · exact False.elim (exclude ok34564411_1 (members h).2.1 p1 h)
  · exact False.elim (exclude ok34564411_2 (members h).2.1 p2 h)
  · exact False.elim (exclude ok34564411_3 (members h).2.1 p3 h)
  · exact False.elim (exclude ok34564411_4 (members h).2.1 p4 h)

theorem admits34565311 (h : Branch ⟨3,4,5,6⟩ ⟨5,3,1,1⟩ v x) : False := by
  have cx := (members h).2.2
  have e : ∀ z ∈ incidences, z ∈ [⟨1,2,3,4⟩, ⟨1,2,4,3⟩, ⟨1,3,3,3⟩, ⟨2,1,3,4⟩, ⟨2,1,4,3⟩, ⟨2,2,2,4⟩, ⟨2,2,3,3⟩, ⟨2,2,4,2⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨2,4,2,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩] ∨ z ∈ [⟨1,1,3,5⟩] ∨ z ∈ [⟨1,1,4,4⟩] ∨ z ∈ [⟨1,1,5,3⟩] ∨ z ∈ [⟨3,5,1,1⟩] := by decide +kernel
  rcases e _ cx with p0|p1|p2|p3|p4
  · exact False.elim (exclude ok34565311_0 (members h).2.1 p0 h)
  · exact False.elim (exclude ok34565311_1 (members h).2.1 p1 h)
  · exact False.elim (exclude ok34565311_2 (members h).2.1 p2 h)
  · exact False.elim (exclude ok34565311_3 (members h).2.1 p3 h)
  · exact False.elim (exclude ok34565311_4 (members h).2.1 p4 h)

theorem initial3456 (h : Branch ⟨3,4,5,6⟩ u v x) : False := by
  have m := cases3456 (forget h)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact admits34561135 h
  · exact admits34561144 h
  · exact admits34561153 h
  · exact admits34561243 h
  · exact admits34561333 h
  · exact admits34562143 h
  · exact admits34562224 h
  · exact admits34562242 h
  · exact admits34562323 h
  · exact admits34562332 h
  · exact admits34562422 h
  · exact admits34563223 h
  · exact admits34563232 h
  · exact admits34563313 h
  · exact admits34563322 h
  · exact admits34563331 h
  · exact admits34563412 h
  · exact admits34563421 h
  · exact admits34563511 h
  · exact admits34564222 h
  · exact admits34564312 h
  · exact admits34564321 h
  · exact admits34564411 h
  · exact admits34565311 h

end NDCSGeneral.Q3.After
