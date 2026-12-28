import NDCSGeneral.Q3.AfterPerm
import NDCSGeneral.Q3.Batch33661135
import NDCSGeneral.Q3.Batch33661144
import NDCSGeneral.Q3.Batch33661153
import NDCSGeneral.Q3.Batch33661234
import NDCSGeneral.Q3.Batch33661243
import NDCSGeneral.Q3.Batch33661333
import NDCSGeneral.Q3.Batch33662134
import NDCSGeneral.Q3.Batch33662143
import NDCSGeneral.Q3.Batch33662224
import NDCSGeneral.Q3.Batch33662233
import NDCSGeneral.Q3.Batch33662242
import NDCSGeneral.Q3.Batch33662323
import NDCSGeneral.Q3.Batch33662332
import NDCSGeneral.Q3.Batch33662422
import NDCSGeneral.Q3.Batch33663133
import NDCSGeneral.Q3.Batch33663223
import NDCSGeneral.Q3.Batch33663232
import NDCSGeneral.Q3.Batch33663313
import NDCSGeneral.Q3.Batch33663322
import NDCSGeneral.Q3.Batch33663331
import NDCSGeneral.Q3.Batch33663412
import NDCSGeneral.Q3.Batch33663421
import NDCSGeneral.Q3.Batch33663511
import NDCSGeneral.Q3.Batch33664222
import NDCSGeneral.Q3.Batch33664312
import NDCSGeneral.Q3.Batch33664321
import NDCSGeneral.Q3.Batch33664411
import NDCSGeneral.Q3.Batch33665311

namespace NDCSGeneral.Q3.After
open Grid Twenty Pure
set_option maxRecDepth 18000
set_option maxHeartbeats 6000000
variable {r u v x : Vec}

theorem admits33661135 (h : Branch ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ v x) : x ∈ [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,1,5,3⟩, ⟨3,5,1,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩] := by
  have cx := (members h).2.2
  have e : ∀ z ∈ incidences, z ∈ [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,1,5,3⟩, ⟨3,5,1,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩] ∨ z ∈ [⟨1,3,3,3⟩, ⟨2,2,3,3⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩, ⟨3,3,2,2⟩] ∨ z ∈ [⟨3,3,1,3⟩] ∨ z ∈ [⟨3,3,3,1⟩] ∨ z ∈ [⟨2,4,2,2⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩] ∨ z ∈ [⟨1,2,3,4⟩, ⟨2,1,3,4⟩, ⟨2,2,2,4⟩] ∨ z ∈ [⟨1,2,4,3⟩, ⟨2,1,4,3⟩, ⟨2,2,4,2⟩] := by decide +kernel
  rcases e _ cx with p0|p1|p2|p3|p4|p5|p6
  · exact p0
  · exact False.elim (exclude ok33661135_0 (members h).2.1 p1 h)
  · exact False.elim (exclude ok33661135_1 (members h).2.1 p2 h)
  · exact False.elim (exclude ok33661135_2 (members h).2.1 p3 h)
  · exact False.elim (exclude ok33661135_3 (members h).2.1 p4 h)
  · exact False.elim (exclude ok33661135_4 (members h).2.1 p5 h)
  · exact False.elim (exclude ok33661135_5 (members h).2.1 p6 h)

theorem admits33661144 (h : Branch ⟨3,3,6,6⟩ ⟨1,1,4,4⟩ v x) : x ∈ [⟨1,1,3,5⟩, ⟨1,1,5,3⟩] := by
  have cx := (members h).2.2
  have e : ∀ z ∈ incidences, z ∈ [⟨1,1,3,5⟩, ⟨1,1,5,3⟩] ∨ z ∈ [⟨1,2,3,4⟩, ⟨1,2,4,3⟩, ⟨1,3,3,3⟩, ⟨2,1,3,4⟩, ⟨2,1,4,3⟩, ⟨2,2,2,4⟩, ⟨2,2,3,3⟩, ⟨2,2,4,2⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨2,4,2,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩] ∨ z ∈ [⟨3,5,1,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩] ∨ z ∈ [⟨1,1,4,4⟩] := by decide +kernel
  rcases e _ cx with p0|p1|p2|p3
  · exact p0
  · exact False.elim (exclude ok33661144_0 (members h).2.1 p1 h)
  · exact False.elim (exclude ok33661144_1 (members h).2.1 p2 h)
  · exact False.elim (exclude ok33661144_2 (members h).2.1 p3 h)

theorem admits33661153 (h : Branch ⟨3,3,6,6⟩ ⟨1,1,5,3⟩ v x) : x ∈ [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,1,5,3⟩, ⟨3,5,1,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩] := by
  have cx := (members h).2.2
  have e : ∀ z ∈ incidences, z ∈ [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,1,5,3⟩, ⟨3,5,1,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩] ∨ z ∈ [⟨1,3,3,3⟩, ⟨2,2,3,3⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩, ⟨3,3,2,2⟩] ∨ z ∈ [⟨3,3,1,3⟩] ∨ z ∈ [⟨3,3,3,1⟩] ∨ z ∈ [⟨2,4,2,2⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩] ∨ z ∈ [⟨1,2,3,4⟩, ⟨2,1,3,4⟩, ⟨2,2,2,4⟩] ∨ z ∈ [⟨1,2,4,3⟩, ⟨2,1,4,3⟩, ⟨2,2,4,2⟩] := by decide +kernel
  rcases e _ cx with p0|p1|p2|p3|p4|p5|p6
  · exact p0
  · exact False.elim (exclude ok33661153_0 (members h).2.1 p1 h)
  · exact False.elim (exclude ok33661153_1 (members h).2.1 p2 h)
  · exact False.elim (exclude ok33661153_2 (members h).2.1 p3 h)
  · exact False.elim (exclude ok33661153_3 (members h).2.1 p4 h)
  · exact False.elim (exclude ok33661153_4 (members h).2.1 p5 h)
  · exact False.elim (exclude ok33661153_5 (members h).2.1 p6 h)

theorem admits33661234 (h : Branch ⟨3,3,6,6⟩ ⟨1,2,3,4⟩ v x) : x ∈ [⟨1,1,3,5⟩] := by
  have cx := (members h).2.2
  have e : ∀ z ∈ incidences, z ∈ [⟨1,1,3,5⟩] ∨ z ∈ [⟨1,1,4,4⟩, ⟨1,2,3,4⟩, ⟨1,2,4,3⟩, ⟨1,3,3,3⟩, ⟨2,1,3,4⟩, ⟨2,1,4,3⟩, ⟨2,2,2,4⟩, ⟨2,2,3,3⟩, ⟨2,2,4,2⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩] ∨ z ∈ [⟨2,4,2,2⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨3,5,1,1⟩, ⟨4,4,1,1⟩] ∨ z ∈ [⟨1,1,5,3⟩] ∨ z ∈ [⟨5,3,1,1⟩] := by decide +kernel
  rcases e _ cx with p0|p1|p2|p3|p4
  · exact p0
  · exact False.elim (exclude ok33661234_0 (members h).2.1 p1 h)
  · exact False.elim (exclude ok33661234_1 (members h).2.1 p2 h)
  · exact False.elim (exclude ok33661234_2 (members h).2.1 p3 h)
  · exact False.elim (exclude ok33661234_3 (members h).2.1 p4 h)

theorem admits33661243 (h : Branch ⟨3,3,6,6⟩ ⟨1,2,4,3⟩ v x) : x ∈ [⟨1,1,5,3⟩] := by
  have cx := (members h).2.2
  have e : ∀ z ∈ incidences, z ∈ [⟨1,1,5,3⟩] ∨ z ∈ [⟨1,1,4,4⟩, ⟨1,2,3,4⟩, ⟨1,2,4,3⟩, ⟨1,3,3,3⟩, ⟨2,1,3,4⟩, ⟨2,1,4,3⟩, ⟨2,2,2,4⟩, ⟨2,2,3,3⟩, ⟨2,2,4,2⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩] ∨ z ∈ [⟨2,4,2,2⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨3,5,1,1⟩, ⟨4,4,1,1⟩] ∨ z ∈ [⟨1,1,3,5⟩] ∨ z ∈ [⟨5,3,1,1⟩] := by decide +kernel
  rcases e _ cx with p0|p1|p2|p3|p4
  · exact p0
  · exact False.elim (exclude ok33661243_0 (members h).2.1 p1 h)
  · exact False.elim (exclude ok33661243_1 (members h).2.1 p2 h)
  · exact False.elim (exclude ok33661243_2 (members h).2.1 p3 h)
  · exact False.elim (exclude ok33661243_3 (members h).2.1 p4 h)

theorem admits33661333 (h : Branch ⟨3,3,6,6⟩ ⟨1,3,3,3⟩ v x) : False := by
  have cx := (members h).2.2
  have e : ∀ z ∈ incidences, z ∈ [⟨1,3,3,3⟩, ⟨2,2,3,3⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨2,4,2,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨3,5,1,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩] ∨ z ∈ [⟨1,1,4,4⟩, ⟨1,2,3,4⟩, ⟨1,2,4,3⟩, ⟨2,1,3,4⟩, ⟨2,1,4,3⟩, ⟨2,2,2,4⟩, ⟨2,2,4,2⟩] ∨ z ∈ [⟨5,3,1,1⟩] ∨ z ∈ [⟨1,1,3,5⟩] ∨ z ∈ [⟨1,1,5,3⟩] := by decide +kernel
  rcases e _ cx with p0|p1|p2|p3|p4
  · exact False.elim (exclude ok33661333_0 (members h).2.1 p0 h)
  · exact False.elim (exclude ok33661333_1 (members h).2.1 p1 h)
  · exact False.elim (exclude ok33661333_2 (members h).2.1 p2 h)
  · exact False.elim (exclude ok33661333_3 (members h).2.1 p3 h)
  · exact False.elim (exclude ok33661333_4 (members h).2.1 p4 h)

theorem admits33662134 (h : Branch ⟨3,3,6,6⟩ ⟨2,1,3,4⟩ v x) : x ∈ [⟨1,1,3,5⟩] := by
  have cx := (members h).2.2
  have e : ∀ z ∈ incidences, z ∈ [⟨1,1,3,5⟩] ∨ z ∈ [⟨1,1,4,4⟩, ⟨1,2,3,4⟩, ⟨1,2,4,3⟩, ⟨1,3,3,3⟩, ⟨2,1,3,4⟩, ⟨2,1,4,3⟩, ⟨2,2,2,4⟩, ⟨2,2,3,3⟩, ⟨2,2,4,2⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨2,4,2,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩] ∨ z ∈ [⟨3,5,1,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩] ∨ z ∈ [⟨1,1,5,3⟩] ∨ z ∈ [⟨5,3,1,1⟩] := by decide +kernel
  rcases e _ cx with p0|p1|p2|p3|p4
  · exact p0
  · exact False.elim (exclude ok33662134_0 (members h).2.1 p1 h)
  · exact False.elim (exclude ok33662134_1 (members h).2.1 p2 h)
  · exact False.elim (exclude ok33662134_2 (members h).2.1 p3 h)
  · exact False.elim (exclude ok33662134_3 (members h).2.1 p4 h)

theorem admits33662143 (h : Branch ⟨3,3,6,6⟩ ⟨2,1,4,3⟩ v x) : x ∈ [⟨1,1,5,3⟩] := by
  have cx := (members h).2.2
  have e : ∀ z ∈ incidences, z ∈ [⟨1,1,5,3⟩] ∨ z ∈ [⟨1,1,4,4⟩, ⟨1,2,3,4⟩, ⟨1,2,4,3⟩, ⟨1,3,3,3⟩, ⟨2,1,3,4⟩, ⟨2,1,4,3⟩, ⟨2,2,2,4⟩, ⟨2,2,3,3⟩, ⟨2,2,4,2⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨2,4,2,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩] ∨ z ∈ [⟨3,5,1,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩] ∨ z ∈ [⟨1,1,3,5⟩] ∨ z ∈ [⟨5,3,1,1⟩] := by decide +kernel
  rcases e _ cx with p0|p1|p2|p3|p4
  · exact p0
  · exact False.elim (exclude ok33662143_0 (members h).2.1 p1 h)
  · exact False.elim (exclude ok33662143_1 (members h).2.1 p2 h)
  · exact False.elim (exclude ok33662143_2 (members h).2.1 p3 h)
  · exact False.elim (exclude ok33662143_3 (members h).2.1 p4 h)

theorem admits33662224 (h : Branch ⟨3,3,6,6⟩ ⟨2,2,2,4⟩ v x) : False := by
  have cx := (members h).2.2
  have e : ∀ z ∈ incidences, z ∈ [⟨1,2,3,4⟩, ⟨1,3,3,3⟩, ⟨2,1,3,4⟩, ⟨2,2,2,4⟩, ⟨2,2,3,3⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨2,4,2,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩] ∨ z ∈ [⟨1,1,4,4⟩, ⟨1,2,4,3⟩, ⟨2,1,4,3⟩, ⟨2,2,4,2⟩] ∨ z ∈ [⟨3,5,1,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩] ∨ z ∈ [⟨1,1,3,5⟩] ∨ z ∈ [⟨1,1,5,3⟩] := by decide +kernel
  rcases e _ cx with p0|p1|p2|p3|p4
  · exact False.elim (exclude ok33662224_0 (members h).2.1 p0 h)
  · exact False.elim (exclude ok33662224_1 (members h).2.1 p1 h)
  · exact False.elim (exclude ok33662224_2 (members h).2.1 p2 h)
  · exact False.elim (exclude ok33662224_3 (members h).2.1 p3 h)
  · exact False.elim (exclude ok33662224_4 (members h).2.1 p4 h)

theorem admits33662233 (h : Branch ⟨3,3,6,6⟩ ⟨2,2,3,3⟩ v x) : False := by
  have cx := (members h).2.2
  have e : ∀ z ∈ incidences, z ∈ [⟨1,2,3,4⟩, ⟨1,2,4,3⟩, ⟨1,3,3,3⟩, ⟨2,1,3,4⟩, ⟨2,1,4,3⟩, ⟨2,2,2,4⟩, ⟨2,2,3,3⟩, ⟨2,2,4,2⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨2,4,2,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩] ∨ z ∈ [⟨3,5,1,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩] ∨ z ∈ [⟨1,1,3,5⟩] ∨ z ∈ [⟨1,1,4,4⟩] ∨ z ∈ [⟨1,1,5,3⟩] := by decide +kernel
  rcases e _ cx with p0|p1|p2|p3|p4
  · exact False.elim (exclude ok33662233_0 (members h).2.1 p0 h)
  · exact False.elim (exclude ok33662233_1 (members h).2.1 p1 h)
  · exact False.elim (exclude ok33662233_2 (members h).2.1 p2 h)
  · exact False.elim (exclude ok33662233_3 (members h).2.1 p3 h)
  · exact False.elim (exclude ok33662233_4 (members h).2.1 p4 h)

theorem admits33662242 (h : Branch ⟨3,3,6,6⟩ ⟨2,2,4,2⟩ v x) : False := by
  have cx := (members h).2.2
  have e : ∀ z ∈ incidences, z ∈ [⟨1,2,4,3⟩, ⟨1,3,3,3⟩, ⟨2,1,4,3⟩, ⟨2,2,3,3⟩, ⟨2,2,4,2⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨2,4,2,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩] ∨ z ∈ [⟨1,1,3,5⟩, ⟨1,2,3,4⟩, ⟨2,1,3,4⟩, ⟨2,2,2,4⟩] ∨ z ∈ [⟨3,5,1,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩] ∨ z ∈ [⟨1,1,4,4⟩] ∨ z ∈ [⟨1,1,5,3⟩] := by decide +kernel
  rcases e _ cx with p0|p1|p2|p3|p4
  · exact False.elim (exclude ok33662242_0 (members h).2.1 p0 h)
  · exact False.elim (exclude ok33662242_1 (members h).2.1 p1 h)
  · exact False.elim (exclude ok33662242_2 (members h).2.1 p2 h)
  · exact False.elim (exclude ok33662242_3 (members h).2.1 p3 h)
  · exact False.elim (exclude ok33662242_4 (members h).2.1 p4 h)

theorem admits33662323 (h : Branch ⟨3,3,6,6⟩ ⟨2,3,2,3⟩ v x) : False := by
  have cx := (members h).2.2
  have e : ∀ z ∈ incidences, z ∈ [⟨1,1,4,4⟩, ⟨1,2,3,4⟩, ⟨1,2,4,3⟩, ⟨1,3,3,3⟩, ⟨2,1,3,4⟩, ⟨2,1,4,3⟩, ⟨2,2,2,4⟩, ⟨2,2,3,3⟩, ⟨2,2,4,2⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩] ∨ z ∈ [⟨2,4,2,2⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨3,5,1,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩] ∨ z ∈ [⟨5,3,1,1⟩] ∨ z ∈ [⟨1,1,3,5⟩] ∨ z ∈ [⟨1,1,5,3⟩] := by decide +kernel
  rcases e _ cx with p0|p1|p2|p3|p4
  · exact False.elim (exclude ok33662323_0 (members h).2.1 p0 h)
  · exact False.elim (exclude ok33662323_1 (members h).2.1 p1 h)
  · exact False.elim (exclude ok33662323_2 (members h).2.1 p2 h)
  · exact False.elim (exclude ok33662323_3 (members h).2.1 p3 h)
  · exact False.elim (exclude ok33662323_4 (members h).2.1 p4 h)

theorem admits33662332 (h : Branch ⟨3,3,6,6⟩ ⟨2,3,3,2⟩ v x) : False := by
  have cx := (members h).2.2
  have e : ∀ z ∈ incidences, z ∈ [⟨1,1,4,4⟩, ⟨1,2,3,4⟩, ⟨1,2,4,3⟩, ⟨1,3,3,3⟩, ⟨2,1,3,4⟩, ⟨2,1,4,3⟩, ⟨2,2,2,4⟩, ⟨2,2,3,3⟩, ⟨2,2,4,2⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩] ∨ z ∈ [⟨2,4,2,2⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨3,5,1,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩] ∨ z ∈ [⟨5,3,1,1⟩] ∨ z ∈ [⟨1,1,3,5⟩] ∨ z ∈ [⟨1,1,5,3⟩] := by decide +kernel
  rcases e _ cx with p0|p1|p2|p3|p4
  · exact False.elim (exclude ok33662332_0 (members h).2.1 p0 h)
  · exact False.elim (exclude ok33662332_1 (members h).2.1 p1 h)
  · exact False.elim (exclude ok33662332_2 (members h).2.1 p2 h)
  · exact False.elim (exclude ok33662332_3 (members h).2.1 p3 h)
  · exact False.elim (exclude ok33662332_4 (members h).2.1 p4 h)

theorem admits33662422 (h : Branch ⟨3,3,6,6⟩ ⟨2,4,2,2⟩ v x) : x ∈ [⟨1,1,3,5⟩, ⟨1,1,5,3⟩] := by
  have cx := (members h).2.2
  have e : ∀ z ∈ incidences, z ∈ [⟨1,1,3,5⟩, ⟨1,1,5,3⟩] ∨ z ∈ [⟨1,3,3,3⟩, ⟨2,2,3,3⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨2,4,2,2⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩] ∨ z ∈ [⟨1,2,3,4⟩, ⟨1,2,4,3⟩, ⟨2,1,3,4⟩, ⟨2,1,4,3⟩, ⟨2,2,2,4⟩, ⟨2,2,4,2⟩, ⟨3,1,3,3⟩] ∨ z ∈ [⟨1,1,4,4⟩] ∨ z ∈ [⟨5,3,1,1⟩] ∨ z ∈ [⟨3,5,1,1⟩] := by decide +kernel
  rcases e _ cx with p0|p1|p2|p3|p4|p5
  · exact p0
  · exact False.elim (exclude ok33662422_0 (members h).2.1 p1 h)
  · exact False.elim (exclude ok33662422_1 (members h).2.1 p2 h)
  · exact False.elim (exclude ok33662422_2 (members h).2.1 p3 h)
  · exact False.elim (exclude ok33662422_3 (members h).2.1 p4 h)
  · exact False.elim (exclude ok33662422_4 (members h).2.1 p5 h)

theorem admits33663133 (h : Branch ⟨3,3,6,6⟩ ⟨3,1,3,3⟩ v x) : False := by
  have cx := (members h).2.2
  have e : ∀ z ∈ incidences, z ∈ [⟨1,1,4,4⟩, ⟨1,2,3,4⟩, ⟨1,2,4,3⟩, ⟨1,3,3,3⟩, ⟨2,1,3,4⟩, ⟨2,1,4,3⟩, ⟨2,2,2,4⟩, ⟨2,2,3,3⟩, ⟨2,2,4,2⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩] ∨ z ∈ [⟨2,4,2,2⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩] ∨ z ∈ [⟨3,5,1,1⟩] ∨ z ∈ [⟨1,1,3,5⟩] ∨ z ∈ [⟨1,1,5,3⟩] := by decide +kernel
  rcases e _ cx with p0|p1|p2|p3|p4
  · exact False.elim (exclude ok33663133_0 (members h).2.1 p0 h)
  · exact False.elim (exclude ok33663133_1 (members h).2.1 p1 h)
  · exact False.elim (exclude ok33663133_2 (members h).2.1 p2 h)
  · exact False.elim (exclude ok33663133_3 (members h).2.1 p3 h)
  · exact False.elim (exclude ok33663133_4 (members h).2.1 p4 h)

theorem admits33663223 (h : Branch ⟨3,3,6,6⟩ ⟨3,2,2,3⟩ v x) : False := by
  have cx := (members h).2.2
  have e : ∀ z ∈ incidences, z ∈ [⟨1,2,3,4⟩, ⟨1,2,4,3⟩, ⟨1,3,3,3⟩, ⟨2,1,3,4⟩, ⟨2,1,4,3⟩, ⟨2,2,2,4⟩, ⟨2,2,3,3⟩, ⟨2,2,4,2⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨2,4,2,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩] ∨ z ∈ [⟨1,1,3,5⟩, ⟨1,1,4,4⟩] ∨ z ∈ [⟨3,5,1,1⟩, ⟨4,4,1,1⟩] ∨ z ∈ [⟨1,1,5,3⟩] ∨ z ∈ [⟨5,3,1,1⟩] := by decide +kernel
  rcases e _ cx with p0|p1|p2|p3|p4
  · exact False.elim (exclude ok33663223_0 (members h).2.1 p0 h)
  · exact False.elim (exclude ok33663223_1 (members h).2.1 p1 h)
  · exact False.elim (exclude ok33663223_2 (members h).2.1 p2 h)
  · exact False.elim (exclude ok33663223_3 (members h).2.1 p3 h)
  · exact False.elim (exclude ok33663223_4 (members h).2.1 p4 h)

theorem admits33663232 (h : Branch ⟨3,3,6,6⟩ ⟨3,2,3,2⟩ v x) : False := by
  have cx := (members h).2.2
  have e : ∀ z ∈ incidences, z ∈ [⟨1,2,3,4⟩, ⟨1,2,4,3⟩, ⟨1,3,3,3⟩, ⟨2,1,3,4⟩, ⟨2,1,4,3⟩, ⟨2,2,2,4⟩, ⟨2,2,3,3⟩, ⟨2,2,4,2⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨2,4,2,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩] ∨ z ∈ [⟨1,1,3,5⟩, ⟨1,1,4,4⟩] ∨ z ∈ [⟨3,5,1,1⟩, ⟨4,4,1,1⟩] ∨ z ∈ [⟨1,1,5,3⟩] ∨ z ∈ [⟨5,3,1,1⟩] := by decide +kernel
  rcases e _ cx with p0|p1|p2|p3|p4
  · exact False.elim (exclude ok33663232_0 (members h).2.1 p0 h)
  · exact False.elim (exclude ok33663232_1 (members h).2.1 p1 h)
  · exact False.elim (exclude ok33663232_2 (members h).2.1 p2 h)
  · exact False.elim (exclude ok33663232_3 (members h).2.1 p3 h)
  · exact False.elim (exclude ok33663232_4 (members h).2.1 p4 h)

theorem admits33663313 (h : Branch ⟨3,3,6,6⟩ ⟨3,3,1,3⟩ v x) : False := by
  have cx := (members h).2.2
  have e : ∀ z ∈ incidences, z ∈ [⟨1,2,3,4⟩, ⟨1,3,3,3⟩, ⟨2,1,3,4⟩, ⟨2,2,2,4⟩, ⟨2,2,3,3⟩, ⟨2,2,4,2⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨2,4,2,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩] ∨ z ∈ [⟨1,1,4,4⟩, ⟨1,2,4,3⟩, ⟨2,1,4,3⟩] ∨ z ∈ [⟨3,5,1,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩] ∨ z ∈ [⟨1,1,3,5⟩] ∨ z ∈ [⟨1,1,5,3⟩] := by decide +kernel
  rcases e _ cx with p0|p1|p2|p3|p4
  · exact False.elim (exclude ok33663313_0 (members h).2.1 p0 h)
  · exact False.elim (exclude ok33663313_1 (members h).2.1 p1 h)
  · exact False.elim (exclude ok33663313_2 (members h).2.1 p2 h)
  · exact False.elim (exclude ok33663313_3 (members h).2.1 p3 h)
  · exact False.elim (exclude ok33663313_4 (members h).2.1 p4 h)

theorem admits33663322 (h : Branch ⟨3,3,6,6⟩ ⟨3,3,2,2⟩ v x) : False := by
  have cx := (members h).2.2
  have e : ∀ z ∈ incidences, z ∈ [⟨1,1,4,4⟩, ⟨1,2,3,4⟩, ⟨1,2,4,3⟩, ⟨1,3,3,3⟩, ⟨2,1,3,4⟩, ⟨2,1,4,3⟩, ⟨2,2,2,4⟩, ⟨2,2,3,3⟩, ⟨2,2,4,2⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨2,4,2,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨4,2,2,2⟩] ∨ z ∈ [⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨3,5,1,1⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩] ∨ z ∈ [⟨1,1,3,5⟩] ∨ z ∈ [⟨1,1,5,3⟩] := by decide +kernel
  rcases e _ cx with p0|p1|p2|p3
  · exact False.elim (exclude ok33663322_0 (members h).2.1 p0 h)
  · exact False.elim (exclude ok33663322_1 (members h).2.1 p1 h)
  · exact False.elim (exclude ok33663322_2 (members h).2.1 p2 h)
  · exact False.elim (exclude ok33663322_3 (members h).2.1 p3 h)

theorem admits33663331 (h : Branch ⟨3,3,6,6⟩ ⟨3,3,3,1⟩ v x) : False := by
  have cx := (members h).2.2
  have e : ∀ z ∈ incidences, z ∈ [⟨1,2,4,3⟩, ⟨1,3,3,3⟩, ⟨2,1,4,3⟩, ⟨2,2,2,4⟩, ⟨2,2,3,3⟩, ⟨2,2,4,2⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨2,4,2,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩] ∨ z ∈ [⟨1,1,3,5⟩, ⟨1,2,3,4⟩, ⟨2,1,3,4⟩] ∨ z ∈ [⟨3,5,1,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩] ∨ z ∈ [⟨1,1,4,4⟩, ⟨1,1,5,3⟩] := by decide +kernel
  rcases e _ cx with p0|p1|p2|p3
  · exact False.elim (exclude ok33663331_0 (members h).2.1 p0 h)
  · exact False.elim (exclude ok33663331_1 (members h).2.1 p1 h)
  · exact False.elim (exclude ok33663331_2 (members h).2.1 p2 h)
  · exact False.elim (exclude ok33663331_3 (members h).2.1 p3 h)

theorem admits33663412 (h : Branch ⟨3,3,6,6⟩ ⟨3,4,1,2⟩ v x) : x ∈ [⟨1,1,3,5⟩, ⟨1,1,5,3⟩] := by
  have cx := (members h).2.2
  have e : ∀ z ∈ incidences, z ∈ [⟨1,1,3,5⟩, ⟨1,1,5,3⟩] ∨ z ∈ [⟨1,3,3,3⟩, ⟨2,2,3,3⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨2,4,2,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨3,5,1,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩] ∨ z ∈ [⟨1,1,4,4⟩, ⟨1,2,3,4⟩, ⟨1,2,4,3⟩, ⟨2,1,3,4⟩, ⟨2,1,4,3⟩, ⟨2,2,2,4⟩, ⟨2,2,4,2⟩] ∨ z ∈ [⟨5,3,1,1⟩] := by decide +kernel
  rcases e _ cx with p0|p1|p2|p3
  · exact p0
  · exact False.elim (exclude ok33663412_0 (members h).2.1 p1 h)
  · exact False.elim (exclude ok33663412_1 (members h).2.1 p2 h)
  · exact False.elim (exclude ok33663412_2 (members h).2.1 p3 h)

theorem admits33663421 (h : Branch ⟨3,3,6,6⟩ ⟨3,4,2,1⟩ v x) : x ∈ [⟨1,1,3,5⟩, ⟨1,1,5,3⟩] := by
  have cx := (members h).2.2
  have e : ∀ z ∈ incidences, z ∈ [⟨1,1,3,5⟩, ⟨1,1,5,3⟩] ∨ z ∈ [⟨1,3,3,3⟩, ⟨2,2,3,3⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨2,4,2,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨3,5,1,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩] ∨ z ∈ [⟨1,1,4,4⟩, ⟨1,2,3,4⟩, ⟨1,2,4,3⟩, ⟨2,1,3,4⟩, ⟨2,1,4,3⟩, ⟨2,2,2,4⟩, ⟨2,2,4,2⟩] ∨ z ∈ [⟨5,3,1,1⟩] := by decide +kernel
  rcases e _ cx with p0|p1|p2|p3
  · exact p0
  · exact False.elim (exclude ok33663421_0 (members h).2.1 p1 h)
  · exact False.elim (exclude ok33663421_1 (members h).2.1 p2 h)
  · exact False.elim (exclude ok33663421_2 (members h).2.1 p3 h)

theorem admits33663511 (h : Branch ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ v x) : x ∈ [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,1,5,3⟩] := by
  have cx := (members h).2.2
  have e : ∀ z ∈ incidences, z ∈ [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,1,5,3⟩] ∨ z ∈ [⟨1,3,3,3⟩, ⟨2,2,3,3⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨2,4,2,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩] ∨ z ∈ [⟨1,2,3,4⟩, ⟨1,2,4,3⟩, ⟨2,1,3,4⟩, ⟨2,1,4,3⟩] ∨ z ∈ [⟨2,2,2,4⟩, ⟨2,2,4,2⟩] ∨ z ∈ [⟨3,5,1,1⟩, ⟨5,3,1,1⟩] := by decide +kernel
  rcases e _ cx with p0|p1|p2|p3|p4
  · exact p0
  · exact False.elim (exclude ok33663511_0 (members h).2.1 p1 h)
  · exact False.elim (exclude ok33663511_1 (members h).2.1 p2 h)
  · exact False.elim (exclude ok33663511_2 (members h).2.1 p3 h)
  · exact False.elim (exclude ok33663511_3 (members h).2.1 p4 h)

theorem admits33664222 (h : Branch ⟨3,3,6,6⟩ ⟨4,2,2,2⟩ v x) : x ∈ [⟨1,1,3,5⟩, ⟨1,1,5,3⟩] := by
  have cx := (members h).2.2
  have e : ∀ z ∈ incidences, z ∈ [⟨1,1,3,5⟩, ⟨1,1,5,3⟩] ∨ z ∈ [⟨1,3,3,3⟩, ⟨2,2,3,3⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩] ∨ z ∈ [⟨1,2,3,4⟩, ⟨1,2,4,3⟩, ⟨2,1,3,4⟩, ⟨2,1,4,3⟩, ⟨2,2,2,4⟩, ⟨2,2,4,2⟩] ∨ z ∈ [⟨2,4,2,2⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨3,5,1,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩] ∨ z ∈ [⟨1,1,4,4⟩] := by decide +kernel
  rcases e _ cx with p0|p1|p2|p3|p4
  · exact p0
  · exact False.elim (exclude ok33664222_0 (members h).2.1 p1 h)
  · exact False.elim (exclude ok33664222_1 (members h).2.1 p2 h)
  · exact False.elim (exclude ok33664222_2 (members h).2.1 p3 h)
  · exact False.elim (exclude ok33664222_3 (members h).2.1 p4 h)

theorem admits33664312 (h : Branch ⟨3,3,6,6⟩ ⟨4,3,1,2⟩ v x) : x ∈ [⟨1,1,3,5⟩, ⟨1,1,5,3⟩] := by
  have cx := (members h).2.2
  have e : ∀ z ∈ incidences, z ∈ [⟨1,1,3,5⟩, ⟨1,1,5,3⟩] ∨ z ∈ [⟨1,3,3,3⟩, ⟨2,2,3,3⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨2,4,2,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨3,5,1,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩] ∨ z ∈ [⟨1,1,4,4⟩, ⟨1,2,3,4⟩, ⟨1,2,4,3⟩, ⟨2,1,3,4⟩, ⟨2,1,4,3⟩, ⟨2,2,2,4⟩, ⟨2,2,4,2⟩] ∨ z ∈ [⟨5,3,1,1⟩] := by decide +kernel
  rcases e _ cx with p0|p1|p2|p3
  · exact p0
  · exact False.elim (exclude ok33664312_0 (members h).2.1 p1 h)
  · exact False.elim (exclude ok33664312_1 (members h).2.1 p2 h)
  · exact False.elim (exclude ok33664312_2 (members h).2.1 p3 h)

theorem admits33664321 (h : Branch ⟨3,3,6,6⟩ ⟨4,3,2,1⟩ v x) : x ∈ [⟨1,1,3,5⟩, ⟨1,1,5,3⟩] := by
  have cx := (members h).2.2
  have e : ∀ z ∈ incidences, z ∈ [⟨1,1,3,5⟩, ⟨1,1,5,3⟩] ∨ z ∈ [⟨1,3,3,3⟩, ⟨2,2,3,3⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨2,4,2,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨3,5,1,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩] ∨ z ∈ [⟨1,1,4,4⟩, ⟨1,2,3,4⟩, ⟨1,2,4,3⟩, ⟨2,1,3,4⟩, ⟨2,1,4,3⟩, ⟨2,2,2,4⟩, ⟨2,2,4,2⟩] ∨ z ∈ [⟨5,3,1,1⟩] := by decide +kernel
  rcases e _ cx with p0|p1|p2|p3
  · exact p0
  · exact False.elim (exclude ok33664321_0 (members h).2.1 p1 h)
  · exact False.elim (exclude ok33664321_1 (members h).2.1 p2 h)
  · exact False.elim (exclude ok33664321_2 (members h).2.1 p3 h)

theorem admits33664411 (h : Branch ⟨3,3,6,6⟩ ⟨4,4,1,1⟩ v x) : x ∈ [⟨1,1,3,5⟩, ⟨1,1,5,3⟩] := by
  have cx := (members h).2.2
  have e : ∀ z ∈ incidences, z ∈ [⟨1,1,3,5⟩, ⟨1,1,5,3⟩] ∨ z ∈ [⟨1,3,3,3⟩, ⟨2,2,3,3⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨2,4,2,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨3,5,1,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩] ∨ z ∈ [⟨1,1,4,4⟩, ⟨1,2,3,4⟩, ⟨1,2,4,3⟩, ⟨2,1,3,4⟩, ⟨2,1,4,3⟩, ⟨2,2,2,4⟩, ⟨2,2,4,2⟩] := by decide +kernel
  rcases e _ cx with p0|p1|p2
  · exact p0
  · exact False.elim (exclude ok33664411_0 (members h).2.1 p1 h)
  · exact False.elim (exclude ok33664411_1 (members h).2.1 p2 h)

theorem admits33665311 (h : Branch ⟨3,3,6,6⟩ ⟨5,3,1,1⟩ v x) : x ∈ [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,1,5,3⟩] := by
  have cx := (members h).2.2
  have e : ∀ z ∈ incidences, z ∈ [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,1,5,3⟩] ∨ z ∈ [⟨1,3,3,3⟩, ⟨2,2,3,3⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨2,4,2,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩] ∨ z ∈ [⟨1,2,3,4⟩, ⟨1,2,4,3⟩, ⟨2,1,3,4⟩, ⟨2,1,4,3⟩] ∨ z ∈ [⟨2,2,2,4⟩, ⟨2,2,4,2⟩] ∨ z ∈ [⟨3,5,1,1⟩, ⟨5,3,1,1⟩] := by decide +kernel
  rcases e _ cx with p0|p1|p2|p3|p4
  · exact p0
  · exact False.elim (exclude ok33665311_0 (members h).2.1 p1 h)
  · exact False.elim (exclude ok33665311_1 (members h).2.1 p2 h)
  · exact False.elim (exclude ok33665311_2 (members h).2.1 p3 h)
  · exact False.elim (exclude ok33665311_3 (members h).2.1 p4 h)

def at3366 (u : Vec) : List Vec :=
  if u = ⟨1,1,3,5⟩ then [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,1,5,3⟩, ⟨3,5,1,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩] else
  if u = ⟨1,1,4,4⟩ then [⟨1,1,3,5⟩, ⟨1,1,5,3⟩] else
  if u = ⟨1,1,5,3⟩ then [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,1,5,3⟩, ⟨3,5,1,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩] else
  if u = ⟨1,2,3,4⟩ then [⟨1,1,3,5⟩] else
  if u = ⟨1,2,4,3⟩ then [⟨1,1,5,3⟩] else
  if u = ⟨2,1,3,4⟩ then [⟨1,1,3,5⟩] else
  if u = ⟨2,1,4,3⟩ then [⟨1,1,5,3⟩] else
  if u = ⟨2,4,2,2⟩ then [⟨1,1,3,5⟩, ⟨1,1,5,3⟩] else
  if u = ⟨3,4,1,2⟩ then [⟨1,1,3,5⟩, ⟨1,1,5,3⟩] else
  if u = ⟨3,4,2,1⟩ then [⟨1,1,3,5⟩, ⟨1,1,5,3⟩] else
  if u = ⟨3,5,1,1⟩ then [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,1,5,3⟩] else
  if u = ⟨4,2,2,2⟩ then [⟨1,1,3,5⟩, ⟨1,1,5,3⟩] else
  if u = ⟨4,3,1,2⟩ then [⟨1,1,3,5⟩, ⟨1,1,5,3⟩] else
  if u = ⟨4,3,2,1⟩ then [⟨1,1,3,5⟩, ⟨1,1,5,3⟩] else
  if u = ⟨4,4,1,1⟩ then [⟨1,1,3,5⟩, ⟨1,1,5,3⟩] else
  if u = ⟨5,3,1,1⟩ then [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,1,5,3⟩] else
  []

theorem initial3366 (h : Branch ⟨3,3,6,6⟩ u v x) : x ∈ at3366 u := by
  have m := (members h).1
  simp only [incidences,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact admits33661135 h
  · exact admits33661144 h
  · exact admits33661153 h
  · exact admits33661234 h
  · exact admits33661243 h
  · exact False.elim (admits33661333 h)
  · exact admits33662134 h
  · exact admits33662143 h
  · exact False.elim (admits33662224 h)
  · exact False.elim (admits33662233 h)
  · exact False.elim (admits33662242 h)
  · exact False.elim (admits33662323 h)
  · exact False.elim (admits33662332 h)
  · exact admits33662422 h
  · exact False.elim (admits33663133 h)
  · exact False.elim (admits33663223 h)
  · exact False.elim (admits33663232 h)
  · exact False.elim (admits33663313 h)
  · exact False.elim (admits33663322 h)
  · exact False.elim (admits33663331 h)
  · exact admits33663412 h
  · exact admits33663421 h
  · exact admits33663511 h
  · exact admits33664222 h
  · exact admits33664312 h
  · exact admits33664321 h
  · exact admits33664411 h
  · exact admits33665311 h

end NDCSGeneral.Q3.After
