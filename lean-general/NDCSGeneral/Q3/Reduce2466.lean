import NDCSGeneral.Q3.AfterPerm
import NDCSGeneral.Q3.Batch24661144
import NDCSGeneral.Q3.Batch24661234
import NDCSGeneral.Q3.Batch24661243
import NDCSGeneral.Q3.Batch24661333
import NDCSGeneral.Q3.Batch24662134
import NDCSGeneral.Q3.Batch24662143
import NDCSGeneral.Q3.Batch24662224
import NDCSGeneral.Q3.Batch24662233
import NDCSGeneral.Q3.Batch24662242
import NDCSGeneral.Q3.Batch24662323
import NDCSGeneral.Q3.Batch24662332
import NDCSGeneral.Q3.Batch24662422
import NDCSGeneral.Q3.Batch24663133
import NDCSGeneral.Q3.Batch24663223
import NDCSGeneral.Q3.Batch24663232
import NDCSGeneral.Q3.Batch24663313
import NDCSGeneral.Q3.Batch24663322
import NDCSGeneral.Q3.Batch24663331
import NDCSGeneral.Q3.Batch24663412
import NDCSGeneral.Q3.Batch24663421
import NDCSGeneral.Q3.Batch24663511
import NDCSGeneral.Q3.Batch24664222
import NDCSGeneral.Q3.Batch24664312
import NDCSGeneral.Q3.Batch24664321
import NDCSGeneral.Q3.Batch24664411
import NDCSGeneral.Q3.Batch24665311

namespace NDCSGeneral.Q3.After
open Grid Twenty Pure
set_option maxRecDepth 18000
set_option maxHeartbeats 6000000
variable {r u v x : Vec}

theorem admits24661135 (h : Branch ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ v x) : x ∈ [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,1,5,3⟩, ⟨1,2,3,4⟩, ⟨1,2,4,3⟩, ⟨1,3,3,3⟩, ⟨2,1,3,4⟩, ⟨2,1,4,3⟩, ⟨2,2,2,4⟩, ⟨2,2,3,3⟩, ⟨2,2,4,2⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨2,4,2,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨3,5,1,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩] := by
  have cx := (members h).2.2
  exact cx

theorem admits24661144 (h : Branch ⟨2,4,6,6⟩ ⟨1,1,4,4⟩ v x) : x ∈ [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,1,5,3⟩, ⟨1,2,3,4⟩, ⟨1,2,4,3⟩, ⟨3,5,1,1⟩, ⟨4,4,1,1⟩] := by
  have cx := (members h).2.2
  have e : ∀ z ∈ incidences, z ∈ [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,1,5,3⟩, ⟨1,2,3,4⟩, ⟨1,2,4,3⟩, ⟨3,5,1,1⟩, ⟨4,4,1,1⟩] ∨ z ∈ [⟨2,2,3,3⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩] ∨ z ∈ [⟨1,3,3,3⟩] ∨ z ∈ [⟨2,4,2,2⟩] ∨ z ∈ [⟨3,4,1,2⟩, ⟨3,4,2,1⟩] ∨ z ∈ [⟨2,1,3,4⟩, ⟨2,1,4,3⟩] ∨ z ∈ [⟨2,2,2,4⟩] ∨ z ∈ [⟨2,2,4,2⟩] ∨ z ∈ [⟨5,3,1,1⟩] := by decide +kernel
  rcases e _ cx with p0|p1|p2|p3|p4|p5|p6|p7|p8
  · exact p0
  · exact False.elim (exclude ok24661144_0 (members h).2.1 p1 h)
  · exact False.elim (exclude ok24661144_1 (members h).2.1 p2 h)
  · exact False.elim (exclude ok24661144_2 (members h).2.1 p3 h)
  · exact False.elim (exclude ok24661144_3 (members h).2.1 p4 h)
  · exact False.elim (exclude ok24661144_4 (members h).2.1 p5 h)
  · exact False.elim (exclude ok24661144_5 (members h).2.1 p6 h)
  · exact False.elim (exclude ok24661144_6 (members h).2.1 p7 h)
  · exact False.elim (exclude ok24661144_7 (members h).2.1 p8 h)

theorem admits24661153 (h : Branch ⟨2,4,6,6⟩ ⟨1,1,5,3⟩ v x) : x ∈ [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,1,5,3⟩, ⟨1,2,3,4⟩, ⟨1,2,4,3⟩, ⟨1,3,3,3⟩, ⟨2,1,3,4⟩, ⟨2,1,4,3⟩, ⟨2,2,2,4⟩, ⟨2,2,3,3⟩, ⟨2,2,4,2⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨2,4,2,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨3,5,1,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩] := by
  have cx := (members h).2.2
  exact cx

theorem admits24661234 (h : Branch ⟨2,4,6,6⟩ ⟨1,2,3,4⟩ v x) : x ∈ [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,1,5,3⟩, ⟨1,2,3,4⟩, ⟨2,1,3,4⟩, ⟨3,5,1,1⟩] := by
  have cx := (members h).2.2
  have e : ∀ z ∈ incidences, z ∈ [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,1,5,3⟩, ⟨1,2,3,4⟩, ⟨2,1,3,4⟩, ⟨3,5,1,1⟩] ∨ z ∈ [⟨1,3,3,3⟩, ⟨2,2,3,3⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩] ∨ z ∈ [⟨2,4,2,2⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨4,4,1,1⟩] ∨ z ∈ [⟨1,2,4,3⟩, ⟨2,1,4,3⟩, ⟨2,2,4,2⟩] ∨ z ∈ [⟨2,2,2,4⟩] ∨ z ∈ [⟨5,3,1,1⟩] := by decide +kernel
  rcases e _ cx with p0|p1|p2|p3|p4|p5
  · exact p0
  · exact False.elim (exclude ok24661234_0 (members h).2.1 p1 h)
  · exact False.elim (exclude ok24661234_1 (members h).2.1 p2 h)
  · exact False.elim (exclude ok24661234_2 (members h).2.1 p3 h)
  · exact False.elim (exclude ok24661234_3 (members h).2.1 p4 h)
  · exact False.elim (exclude ok24661234_4 (members h).2.1 p5 h)

theorem admits24661243 (h : Branch ⟨2,4,6,6⟩ ⟨1,2,4,3⟩ v x) : x ∈ [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,1,5,3⟩, ⟨1,2,4,3⟩, ⟨2,1,4,3⟩, ⟨3,5,1,1⟩] := by
  have cx := (members h).2.2
  have e : ∀ z ∈ incidences, z ∈ [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,1,5,3⟩, ⟨1,2,4,3⟩, ⟨2,1,4,3⟩, ⟨3,5,1,1⟩] ∨ z ∈ [⟨1,3,3,3⟩, ⟨2,2,3,3⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩] ∨ z ∈ [⟨2,4,2,2⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨4,4,1,1⟩] ∨ z ∈ [⟨1,2,3,4⟩, ⟨2,1,3,4⟩, ⟨2,2,2,4⟩] ∨ z ∈ [⟨2,2,4,2⟩] ∨ z ∈ [⟨5,3,1,1⟩] := by decide +kernel
  rcases e _ cx with p0|p1|p2|p3|p4|p5
  · exact p0
  · exact False.elim (exclude ok24661243_0 (members h).2.1 p1 h)
  · exact False.elim (exclude ok24661243_1 (members h).2.1 p2 h)
  · exact False.elim (exclude ok24661243_2 (members h).2.1 p3 h)
  · exact False.elim (exclude ok24661243_3 (members h).2.1 p4 h)
  · exact False.elim (exclude ok24661243_4 (members h).2.1 p5 h)

theorem admits24661333 (h : Branch ⟨2,4,6,6⟩ ⟨1,3,3,3⟩ v x) : x ∈ [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,1,5,3⟩] := by
  have cx := (members h).2.2
  have e : ∀ z ∈ incidences, z ∈ [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,1,5,3⟩] ∨ z ∈ [⟨1,3,3,3⟩, ⟨2,2,3,3⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩] ∨ z ∈ [⟨2,4,2,2⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩] ∨ z ∈ [⟨1,2,3,4⟩, ⟨1,2,4,3⟩] ∨ z ∈ [⟨2,1,3,4⟩, ⟨2,1,4,3⟩] ∨ z ∈ [⟨2,2,2,4⟩] ∨ z ∈ [⟨2,2,4,2⟩] ∨ z ∈ [⟨3,5,1,1⟩] := by decide +kernel
  rcases e _ cx with p0|p1|p2|p3|p4|p5|p6|p7
  · exact p0
  · exact False.elim (exclude ok24661333_0 (members h).2.1 p1 h)
  · exact False.elim (exclude ok24661333_1 (members h).2.1 p2 h)
  · exact False.elim (exclude ok24661333_2 (members h).2.1 p3 h)
  · exact False.elim (exclude ok24661333_3 (members h).2.1 p4 h)
  · exact False.elim (exclude ok24661333_4 (members h).2.1 p5 h)
  · exact False.elim (exclude ok24661333_5 (members h).2.1 p6 h)
  · exact False.elim (exclude ok24661333_6 (members h).2.1 p7 h)

theorem admits24662134 (h : Branch ⟨2,4,6,6⟩ ⟨2,1,3,4⟩ v x) : x ∈ [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,1,5,3⟩, ⟨3,5,1,1⟩] := by
  have cx := (members h).2.2
  have e : ∀ z ∈ incidences, z ∈ [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,1,5,3⟩, ⟨3,5,1,1⟩] ∨ z ∈ [⟨1,3,3,3⟩, ⟨2,2,3,3⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨2,4,2,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩] ∨ z ∈ [⟨1,2,3,4⟩, ⟨2,1,3,4⟩, ⟨2,2,2,4⟩] ∨ z ∈ [⟨1,2,4,3⟩, ⟨2,1,4,3⟩, ⟨2,2,4,2⟩] ∨ z ∈ [⟨5,3,1,1⟩] ∨ z ∈ [⟨4,4,1,1⟩] := by decide +kernel
  rcases e _ cx with p0|p1|p2|p3|p4|p5
  · exact p0
  · exact False.elim (exclude ok24662134_0 (members h).2.1 p1 h)
  · exact False.elim (exclude ok24662134_1 (members h).2.1 p2 h)
  · exact False.elim (exclude ok24662134_2 (members h).2.1 p3 h)
  · exact False.elim (exclude ok24662134_3 (members h).2.1 p4 h)
  · exact False.elim (exclude ok24662134_4 (members h).2.1 p5 h)

theorem admits24662143 (h : Branch ⟨2,4,6,6⟩ ⟨2,1,4,3⟩ v x) : x ∈ [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,1,5,3⟩, ⟨3,5,1,1⟩] := by
  have cx := (members h).2.2
  have e : ∀ z ∈ incidences, z ∈ [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,1,5,3⟩, ⟨3,5,1,1⟩] ∨ z ∈ [⟨1,3,3,3⟩, ⟨2,2,3,3⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨2,4,2,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩] ∨ z ∈ [⟨1,2,3,4⟩, ⟨2,1,3,4⟩, ⟨2,2,2,4⟩] ∨ z ∈ [⟨1,2,4,3⟩, ⟨2,1,4,3⟩, ⟨2,2,4,2⟩] ∨ z ∈ [⟨5,3,1,1⟩] ∨ z ∈ [⟨4,4,1,1⟩] := by decide +kernel
  rcases e _ cx with p0|p1|p2|p3|p4|p5
  · exact p0
  · exact False.elim (exclude ok24662143_0 (members h).2.1 p1 h)
  · exact False.elim (exclude ok24662143_1 (members h).2.1 p2 h)
  · exact False.elim (exclude ok24662143_2 (members h).2.1 p3 h)
  · exact False.elim (exclude ok24662143_3 (members h).2.1 p4 h)
  · exact False.elim (exclude ok24662143_4 (members h).2.1 p5 h)

theorem admits24662224 (h : Branch ⟨2,4,6,6⟩ ⟨2,2,2,4⟩ v x) : x ∈ [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,1,5,3⟩, ⟨3,5,1,1⟩] := by
  have cx := (members h).2.2
  have e : ∀ z ∈ incidences, z ∈ [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,1,5,3⟩, ⟨3,5,1,1⟩] ∨ z ∈ [⟨1,2,4,3⟩, ⟨1,3,3,3⟩, ⟨2,1,4,3⟩, ⟨2,2,3,3⟩, ⟨2,2,4,2⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩] ∨ z ∈ [⟨2,4,2,2⟩, ⟨3,3,1,3⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩] ∨ z ∈ [⟨1,2,3,4⟩, ⟨2,1,3,4⟩, ⟨2,2,2,4⟩] ∨ z ∈ [⟨5,3,1,1⟩] := by decide +kernel
  rcases e _ cx with p0|p1|p2|p3|p4
  · exact p0
  · exact False.elim (exclude ok24662224_0 (members h).2.1 p1 h)
  · exact False.elim (exclude ok24662224_1 (members h).2.1 p2 h)
  · exact False.elim (exclude ok24662224_2 (members h).2.1 p3 h)
  · exact False.elim (exclude ok24662224_3 (members h).2.1 p4 h)

theorem admits24662233 (h : Branch ⟨2,4,6,6⟩ ⟨2,2,3,3⟩ v x) : x ∈ [⟨1,1,3,5⟩, ⟨1,1,5,3⟩] := by
  have cx := (members h).2.2
  have e : ∀ z ∈ incidences, z ∈ [⟨1,1,3,5⟩, ⟨1,1,5,3⟩] ∨ z ∈ [⟨1,2,3,4⟩, ⟨1,2,4,3⟩, ⟨1,3,3,3⟩, ⟨2,1,3,4⟩, ⟨2,1,4,3⟩, ⟨2,2,2,4⟩, ⟨2,2,3,3⟩, ⟨2,2,4,2⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩] ∨ z ∈ [⟨2,4,2,2⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩] ∨ z ∈ [⟨1,1,4,4⟩] ∨ z ∈ [⟨3,5,1,1⟩] := by decide +kernel
  rcases e _ cx with p0|p1|p2|p3|p4
  · exact p0
  · exact False.elim (exclude ok24662233_0 (members h).2.1 p1 h)
  · exact False.elim (exclude ok24662233_1 (members h).2.1 p2 h)
  · exact False.elim (exclude ok24662233_2 (members h).2.1 p3 h)
  · exact False.elim (exclude ok24662233_3 (members h).2.1 p4 h)

theorem admits24662242 (h : Branch ⟨2,4,6,6⟩ ⟨2,2,4,2⟩ v x) : x ∈ [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,1,5,3⟩, ⟨3,5,1,1⟩] := by
  have cx := (members h).2.2
  have e : ∀ z ∈ incidences, z ∈ [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,1,5,3⟩, ⟨3,5,1,1⟩] ∨ z ∈ [⟨1,2,3,4⟩, ⟨1,3,3,3⟩, ⟨2,1,3,4⟩, ⟨2,2,2,4⟩, ⟨2,2,3,3⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩] ∨ z ∈ [⟨2,4,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩] ∨ z ∈ [⟨1,2,4,3⟩, ⟨2,1,4,3⟩, ⟨2,2,4,2⟩] ∨ z ∈ [⟨5,3,1,1⟩] := by decide +kernel
  rcases e _ cx with p0|p1|p2|p3|p4
  · exact p0
  · exact False.elim (exclude ok24662242_0 (members h).2.1 p1 h)
  · exact False.elim (exclude ok24662242_1 (members h).2.1 p2 h)
  · exact False.elim (exclude ok24662242_2 (members h).2.1 p3 h)
  · exact False.elim (exclude ok24662242_3 (members h).2.1 p4 h)

theorem admits24662323 (h : Branch ⟨2,4,6,6⟩ ⟨2,3,2,3⟩ v x) : x ∈ [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,1,5,3⟩] := by
  have cx := (members h).2.2
  have e : ∀ z ∈ incidences, z ∈ [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,1,5,3⟩] ∨ z ∈ [⟨1,3,3,3⟩, ⟨2,2,3,3⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨2,4,2,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩] ∨ z ∈ [⟨1,2,3,4⟩, ⟨1,2,4,3⟩, ⟨2,1,3,4⟩, ⟨2,1,4,3⟩, ⟨2,2,2,4⟩, ⟨2,2,4,2⟩] ∨ z ∈ [⟨3,5,1,1⟩, ⟨5,3,1,1⟩] := by decide +kernel
  rcases e _ cx with p0|p1|p2|p3
  · exact p0
  · exact False.elim (exclude ok24662323_0 (members h).2.1 p1 h)
  · exact False.elim (exclude ok24662323_1 (members h).2.1 p2 h)
  · exact False.elim (exclude ok24662323_2 (members h).2.1 p3 h)

theorem admits24662332 (h : Branch ⟨2,4,6,6⟩ ⟨2,3,3,2⟩ v x) : x ∈ [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,1,5,3⟩] := by
  have cx := (members h).2.2
  have e : ∀ z ∈ incidences, z ∈ [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,1,5,3⟩] ∨ z ∈ [⟨1,3,3,3⟩, ⟨2,2,3,3⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨2,4,2,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩] ∨ z ∈ [⟨1,2,3,4⟩, ⟨1,2,4,3⟩, ⟨2,1,3,4⟩, ⟨2,1,4,3⟩] ∨ z ∈ [⟨3,5,1,1⟩, ⟨5,3,1,1⟩] ∨ z ∈ [⟨2,2,2,4⟩] ∨ z ∈ [⟨2,2,4,2⟩] := by decide +kernel
  rcases e _ cx with p0|p1|p2|p3|p4|p5
  · exact p0
  · exact False.elim (exclude ok24662332_0 (members h).2.1 p1 h)
  · exact False.elim (exclude ok24662332_1 (members h).2.1 p2 h)
  · exact False.elim (exclude ok24662332_2 (members h).2.1 p3 h)
  · exact False.elim (exclude ok24662332_3 (members h).2.1 p4 h)
  · exact False.elim (exclude ok24662332_4 (members h).2.1 p5 h)

theorem admits24662422 (h : Branch ⟨2,4,6,6⟩ ⟨2,4,2,2⟩ v x) : x ∈ [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,1,5,3⟩, ⟨1,2,3,4⟩, ⟨1,2,4,3⟩] := by
  have cx := (members h).2.2
  have e : ∀ z ∈ incidences, z ∈ [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,1,5,3⟩, ⟨1,2,3,4⟩, ⟨1,2,4,3⟩] ∨ z ∈ [⟨1,3,3,3⟩, ⟨2,2,3,3⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨2,4,2,2⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨4,2,2,2⟩] ∨ z ∈ [⟨2,1,3,4⟩, ⟨2,1,4,3⟩, ⟨3,1,3,3⟩] ∨ z ∈ [⟨3,5,1,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩] ∨ z ∈ [⟨4,3,1,2⟩, ⟨4,3,2,1⟩] ∨ z ∈ [⟨2,2,2,4⟩] ∨ z ∈ [⟨2,2,4,2⟩] := by decide +kernel
  rcases e _ cx with p0|p1|p2|p3|p4|p5|p6
  · exact p0
  · exact False.elim (exclude ok24662422_0 (members h).2.1 p1 h)
  · exact False.elim (exclude ok24662422_1 (members h).2.1 p2 h)
  · exact False.elim (exclude ok24662422_2 (members h).2.1 p3 h)
  · exact False.elim (exclude ok24662422_3 (members h).2.1 p4 h)
  · exact False.elim (exclude ok24662422_4 (members h).2.1 p5 h)
  · exact False.elim (exclude ok24662422_5 (members h).2.1 p6 h)

theorem admits24663133 (h : Branch ⟨2,4,6,6⟩ ⟨3,1,3,3⟩ v x) : x ∈ [⟨1,1,3,5⟩, ⟨1,1,5,3⟩] := by
  have cx := (members h).2.2
  have e : ∀ z ∈ incidences, z ∈ [⟨1,1,3,5⟩, ⟨1,1,5,3⟩] ∨ z ∈ [⟨1,3,3,3⟩, ⟨2,2,3,3⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨2,4,2,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩] ∨ z ∈ [⟨1,1,4,4⟩, ⟨1,2,3,4⟩, ⟨1,2,4,3⟩, ⟨2,1,3,4⟩, ⟨2,1,4,3⟩, ⟨2,2,2,4⟩, ⟨2,2,4,2⟩] ∨ z ∈ [⟨3,5,1,1⟩] := by decide +kernel
  rcases e _ cx with p0|p1|p2|p3
  · exact p0
  · exact False.elim (exclude ok24663133_0 (members h).2.1 p1 h)
  · exact False.elim (exclude ok24663133_1 (members h).2.1 p2 h)
  · exact False.elim (exclude ok24663133_2 (members h).2.1 p3 h)

theorem admits24663223 (h : Branch ⟨2,4,6,6⟩ ⟨3,2,2,3⟩ v x) : x ∈ [⟨1,1,3,5⟩, ⟨1,1,5,3⟩] := by
  have cx := (members h).2.2
  have e : ∀ z ∈ incidences, z ∈ [⟨1,1,3,5⟩, ⟨1,1,5,3⟩] ∨ z ∈ [⟨1,1,4,4⟩, ⟨1,2,3,4⟩, ⟨1,2,4,3⟩, ⟨1,3,3,3⟩, ⟨2,1,3,4⟩, ⟨2,1,4,3⟩, ⟨2,2,2,4⟩, ⟨2,2,3,3⟩, ⟨2,2,4,2⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨4,2,2,2⟩] ∨ z ∈ [⟨2,4,2,2⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩] ∨ z ∈ [⟨3,5,1,1⟩] := by decide +kernel
  rcases e _ cx with p0|p1|p2|p3
  · exact p0
  · exact False.elim (exclude ok24663223_0 (members h).2.1 p1 h)
  · exact False.elim (exclude ok24663223_1 (members h).2.1 p2 h)
  · exact False.elim (exclude ok24663223_2 (members h).2.1 p3 h)

theorem admits24663232 (h : Branch ⟨2,4,6,6⟩ ⟨3,2,3,2⟩ v x) : x ∈ [⟨1,1,3,5⟩, ⟨1,1,5,3⟩] := by
  have cx := (members h).2.2
  have e : ∀ z ∈ incidences, z ∈ [⟨1,1,3,5⟩, ⟨1,1,5,3⟩] ∨ z ∈ [⟨1,3,3,3⟩, ⟨2,2,3,3⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨2,4,2,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩] ∨ z ∈ [⟨1,1,4,4⟩, ⟨1,2,3,4⟩, ⟨1,2,4,3⟩, ⟨2,1,3,4⟩, ⟨2,1,4,3⟩, ⟨2,2,2,4⟩, ⟨2,2,4,2⟩] ∨ z ∈ [⟨3,5,1,1⟩] := by decide +kernel
  rcases e _ cx with p0|p1|p2|p3
  · exact p0
  · exact False.elim (exclude ok24663232_0 (members h).2.1 p1 h)
  · exact False.elim (exclude ok24663232_1 (members h).2.1 p2 h)
  · exact False.elim (exclude ok24663232_2 (members h).2.1 p3 h)

theorem admits24663313 (h : Branch ⟨2,4,6,6⟩ ⟨3,3,1,3⟩ v x) : x ∈ [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,1,5,3⟩] := by
  have cx := (members h).2.2
  have e : ∀ z ∈ incidences, z ∈ [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,1,5,3⟩] ∨ z ∈ [⟨1,3,3,3⟩, ⟨2,2,3,3⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨2,4,2,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩] ∨ z ∈ [⟨1,2,4,3⟩, ⟨2,1,3,4⟩, ⟨2,1,4,3⟩] ∨ z ∈ [⟨3,5,1,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩] ∨ z ∈ [⟨1,2,3,4⟩, ⟨2,2,2,4⟩] ∨ z ∈ [⟨2,2,4,2⟩] := by decide +kernel
  rcases e _ cx with p0|p1|p2|p3|p4|p5
  · exact p0
  · exact False.elim (exclude ok24663313_0 (members h).2.1 p1 h)
  · exact False.elim (exclude ok24663313_1 (members h).2.1 p2 h)
  · exact False.elim (exclude ok24663313_2 (members h).2.1 p3 h)
  · exact False.elim (exclude ok24663313_3 (members h).2.1 p4 h)
  · exact False.elim (exclude ok24663313_4 (members h).2.1 p5 h)

theorem admits24663322 (h : Branch ⟨2,4,6,6⟩ ⟨3,3,2,2⟩ v x) : x ∈ [⟨1,1,3,5⟩, ⟨1,1,5,3⟩] := by
  have cx := (members h).2.2
  have e : ∀ z ∈ incidences, z ∈ [⟨1,1,3,5⟩, ⟨1,1,5,3⟩] ∨ z ∈ [⟨1,3,3,3⟩, ⟨2,2,2,4⟩, ⟨2,2,3,3⟩, ⟨2,2,4,2⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨2,4,2,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨5,3,1,1⟩] ∨ z ∈ [⟨1,1,4,4⟩, ⟨1,2,3,4⟩, ⟨1,2,4,3⟩, ⟨2,1,3,4⟩, ⟨2,1,4,3⟩] ∨ z ∈ [⟨3,5,1,1⟩, ⟨4,4,1,1⟩] := by decide +kernel
  rcases e _ cx with p0|p1|p2|p3
  · exact p0
  · exact False.elim (exclude ok24663322_0 (members h).2.1 p1 h)
  · exact False.elim (exclude ok24663322_1 (members h).2.1 p2 h)
  · exact False.elim (exclude ok24663322_2 (members h).2.1 p3 h)

theorem admits24663331 (h : Branch ⟨2,4,6,6⟩ ⟨3,3,3,1⟩ v x) : x ∈ [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,1,5,3⟩] := by
  have cx := (members h).2.2
  have e : ∀ z ∈ incidences, z ∈ [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,1,5,3⟩] ∨ z ∈ [⟨1,3,3,3⟩, ⟨2,2,3,3⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨2,4,2,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩] ∨ z ∈ [⟨1,2,3,4⟩, ⟨2,1,3,4⟩, ⟨2,1,4,3⟩] ∨ z ∈ [⟨3,5,1,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩] ∨ z ∈ [⟨1,2,4,3⟩, ⟨2,2,4,2⟩] ∨ z ∈ [⟨2,2,2,4⟩] := by decide +kernel
  rcases e _ cx with p0|p1|p2|p3|p4|p5
  · exact p0
  · exact False.elim (exclude ok24663331_0 (members h).2.1 p1 h)
  · exact False.elim (exclude ok24663331_1 (members h).2.1 p2 h)
  · exact False.elim (exclude ok24663331_2 (members h).2.1 p3 h)
  · exact False.elim (exclude ok24663331_3 (members h).2.1 p4 h)
  · exact False.elim (exclude ok24663331_4 (members h).2.1 p5 h)

theorem admits24663412 (h : Branch ⟨2,4,6,6⟩ ⟨3,4,1,2⟩ v x) : x ∈ [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,1,5,3⟩, ⟨1,2,3,4⟩] := by
  have cx := (members h).2.2
  have e : ∀ z ∈ incidences, z ∈ [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,1,5,3⟩, ⟨1,2,3,4⟩] ∨ z ∈ [⟨1,3,3,3⟩, ⟨2,2,3,3⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨2,4,2,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩] ∨ z ∈ [⟨3,5,1,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩] ∨ z ∈ [⟨1,2,4,3⟩, ⟨2,2,4,2⟩] ∨ z ∈ [⟨2,1,3,4⟩, ⟨2,2,2,4⟩] ∨ z ∈ [⟨2,1,4,3⟩] := by decide +kernel
  rcases e _ cx with p0|p1|p2|p3|p4|p5
  · exact p0
  · exact False.elim (exclude ok24663412_0 (members h).2.1 p1 h)
  · exact False.elim (exclude ok24663412_1 (members h).2.1 p2 h)
  · exact False.elim (exclude ok24663412_2 (members h).2.1 p3 h)
  · exact False.elim (exclude ok24663412_3 (members h).2.1 p4 h)
  · exact False.elim (exclude ok24663412_4 (members h).2.1 p5 h)

theorem admits24663421 (h : Branch ⟨2,4,6,6⟩ ⟨3,4,2,1⟩ v x) : x ∈ [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,1,5,3⟩, ⟨1,2,4,3⟩] := by
  have cx := (members h).2.2
  have e : ∀ z ∈ incidences, z ∈ [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,1,5,3⟩, ⟨1,2,4,3⟩] ∨ z ∈ [⟨1,3,3,3⟩, ⟨2,2,3,3⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨2,4,2,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩] ∨ z ∈ [⟨3,5,1,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩] ∨ z ∈ [⟨1,2,3,4⟩, ⟨2,2,2,4⟩] ∨ z ∈ [⟨2,1,4,3⟩, ⟨2,2,4,2⟩] ∨ z ∈ [⟨2,1,3,4⟩] := by decide +kernel
  rcases e _ cx with p0|p1|p2|p3|p4|p5
  · exact p0
  · exact False.elim (exclude ok24663421_0 (members h).2.1 p1 h)
  · exact False.elim (exclude ok24663421_1 (members h).2.1 p2 h)
  · exact False.elim (exclude ok24663421_2 (members h).2.1 p3 h)
  · exact False.elim (exclude ok24663421_3 (members h).2.1 p4 h)
  · exact False.elim (exclude ok24663421_4 (members h).2.1 p5 h)

theorem admits24663511 (h : Branch ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ v x) : x ∈ [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,1,5,3⟩, ⟨1,2,3,4⟩, ⟨1,2,4,3⟩, ⟨1,3,3,3⟩, ⟨2,1,3,4⟩, ⟨2,1,4,3⟩, ⟨2,2,2,4⟩, ⟨2,2,4,2⟩] := by
  have cx := (members h).2.2
  have e : ∀ z ∈ incidences, z ∈ [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,1,5,3⟩, ⟨1,2,3,4⟩, ⟨1,2,4,3⟩, ⟨1,3,3,3⟩, ⟨2,1,3,4⟩, ⟨2,1,4,3⟩, ⟨2,2,2,4⟩, ⟨2,2,4,2⟩] ∨ z ∈ [⟨2,4,2,2⟩, ⟨3,3,2,2⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩] ∨ z ∈ [⟨2,2,3,3⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩] ∨ z ∈ [⟨3,1,3,3⟩] ∨ z ∈ [⟨3,3,1,3⟩] ∨ z ∈ [⟨3,3,3,1⟩] ∨ z ∈ [⟨3,5,1,1⟩] := by decide +kernel
  rcases e _ cx with p0|p1|p2|p3|p4|p5|p6
  · exact p0
  · exact False.elim (exclude ok24663511_0 (members h).2.1 p1 h)
  · exact False.elim (exclude ok24663511_1 (members h).2.1 p2 h)
  · exact False.elim (exclude ok24663511_2 (members h).2.1 p3 h)
  · exact False.elim (exclude ok24663511_3 (members h).2.1 p4 h)
  · exact False.elim (exclude ok24663511_4 (members h).2.1 p5 h)
  · exact False.elim (exclude ok24663511_5 (members h).2.1 p6 h)

theorem admits24664222 (h : Branch ⟨2,4,6,6⟩ ⟨4,2,2,2⟩ v x) : x ∈ [⟨1,1,3,5⟩, ⟨1,1,5,3⟩] := by
  have cx := (members h).2.2
  have e : ∀ z ∈ incidences, z ∈ [⟨1,1,3,5⟩, ⟨1,1,5,3⟩] ∨ z ∈ [⟨1,3,3,3⟩, ⟨2,2,3,3⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨2,4,2,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩] ∨ z ∈ [⟨1,1,4,4⟩, ⟨1,2,3,4⟩, ⟨1,2,4,3⟩, ⟨2,1,3,4⟩, ⟨2,1,4,3⟩, ⟨2,2,2,4⟩, ⟨2,2,4,2⟩] ∨ z ∈ [⟨3,5,1,1⟩] := by decide +kernel
  rcases e _ cx with p0|p1|p2|p3
  · exact p0
  · exact False.elim (exclude ok24664222_0 (members h).2.1 p1 h)
  · exact False.elim (exclude ok24664222_1 (members h).2.1 p2 h)
  · exact False.elim (exclude ok24664222_2 (members h).2.1 p3 h)

theorem admits24664312 (h : Branch ⟨2,4,6,6⟩ ⟨4,3,1,2⟩ v x) : x ∈ [⟨1,1,3,5⟩, ⟨1,1,5,3⟩] := by
  have cx := (members h).2.2
  have e : ∀ z ∈ incidences, z ∈ [⟨1,1,3,5⟩, ⟨1,1,5,3⟩] ∨ z ∈ [⟨1,3,3,3⟩, ⟨2,2,3,3⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨2,4,2,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩] ∨ z ∈ [⟨1,1,4,4⟩, ⟨1,2,3,4⟩, ⟨1,2,4,3⟩, ⟨2,1,3,4⟩, ⟨2,1,4,3⟩, ⟨2,2,2,4⟩, ⟨2,2,4,2⟩] ∨ z ∈ [⟨3,5,1,1⟩] := by decide +kernel
  rcases e _ cx with p0|p1|p2|p3
  · exact p0
  · exact False.elim (exclude ok24664312_0 (members h).2.1 p1 h)
  · exact False.elim (exclude ok24664312_1 (members h).2.1 p2 h)
  · exact False.elim (exclude ok24664312_2 (members h).2.1 p3 h)

theorem admits24664321 (h : Branch ⟨2,4,6,6⟩ ⟨4,3,2,1⟩ v x) : x ∈ [⟨1,1,3,5⟩, ⟨1,1,5,3⟩] := by
  have cx := (members h).2.2
  have e : ∀ z ∈ incidences, z ∈ [⟨1,1,3,5⟩, ⟨1,1,5,3⟩] ∨ z ∈ [⟨1,3,3,3⟩, ⟨2,2,3,3⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨2,4,2,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩] ∨ z ∈ [⟨1,1,4,4⟩, ⟨1,2,3,4⟩, ⟨1,2,4,3⟩, ⟨2,1,3,4⟩, ⟨2,1,4,3⟩, ⟨2,2,2,4⟩, ⟨2,2,4,2⟩] ∨ z ∈ [⟨3,5,1,1⟩] := by decide +kernel
  rcases e _ cx with p0|p1|p2|p3
  · exact p0
  · exact False.elim (exclude ok24664321_0 (members h).2.1 p1 h)
  · exact False.elim (exclude ok24664321_1 (members h).2.1 p2 h)
  · exact False.elim (exclude ok24664321_2 (members h).2.1 p3 h)

theorem admits24664411 (h : Branch ⟨2,4,6,6⟩ ⟨4,4,1,1⟩ v x) : x ∈ [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,1,5,3⟩] := by
  have cx := (members h).2.2
  have e : ∀ z ∈ incidences, z ∈ [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,1,5,3⟩] ∨ z ∈ [⟨1,3,3,3⟩, ⟨2,2,3,3⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨2,4,2,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩] ∨ z ∈ [⟨2,1,3,4⟩, ⟨2,1,4,3⟩, ⟨2,2,2,4⟩, ⟨2,2,4,2⟩] ∨ z ∈ [⟨1,2,3,4⟩, ⟨1,2,4,3⟩] ∨ z ∈ [⟨3,5,1,1⟩] := by decide +kernel
  rcases e _ cx with p0|p1|p2|p3|p4
  · exact p0
  · exact False.elim (exclude ok24664411_0 (members h).2.1 p1 h)
  · exact False.elim (exclude ok24664411_1 (members h).2.1 p2 h)
  · exact False.elim (exclude ok24664411_2 (members h).2.1 p3 h)
  · exact False.elim (exclude ok24664411_3 (members h).2.1 p4 h)

theorem admits24665311 (h : Branch ⟨2,4,6,6⟩ ⟨5,3,1,1⟩ v x) : x ∈ [⟨1,1,3,5⟩, ⟨1,1,5,3⟩] := by
  have cx := (members h).2.2
  have e : ∀ z ∈ incidences, z ∈ [⟨1,1,3,5⟩, ⟨1,1,5,3⟩] ∨ z ∈ [⟨1,3,3,3⟩, ⟨2,2,3,3⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨2,4,2,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩] ∨ z ∈ [⟨1,1,4,4⟩, ⟨1,2,3,4⟩, ⟨1,2,4,3⟩, ⟨2,1,3,4⟩, ⟨2,1,4,3⟩, ⟨2,2,2,4⟩, ⟨2,2,4,2⟩] ∨ z ∈ [⟨3,5,1,1⟩] := by decide +kernel
  rcases e _ cx with p0|p1|p2|p3
  · exact p0
  · exact False.elim (exclude ok24665311_0 (members h).2.1 p1 h)
  · exact False.elim (exclude ok24665311_1 (members h).2.1 p2 h)
  · exact False.elim (exclude ok24665311_2 (members h).2.1 p3 h)

def at2466 (u : Vec) : List Vec :=
  if u = ⟨1,1,3,5⟩ then [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,1,5,3⟩, ⟨1,2,3,4⟩, ⟨1,2,4,3⟩, ⟨1,3,3,3⟩, ⟨2,1,3,4⟩, ⟨2,1,4,3⟩, ⟨2,2,2,4⟩, ⟨2,2,3,3⟩, ⟨2,2,4,2⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨2,4,2,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨3,5,1,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩] else
  if u = ⟨1,1,4,4⟩ then [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,1,5,3⟩, ⟨1,2,3,4⟩, ⟨1,2,4,3⟩, ⟨3,5,1,1⟩, ⟨4,4,1,1⟩] else
  if u = ⟨1,1,5,3⟩ then [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,1,5,3⟩, ⟨1,2,3,4⟩, ⟨1,2,4,3⟩, ⟨1,3,3,3⟩, ⟨2,1,3,4⟩, ⟨2,1,4,3⟩, ⟨2,2,2,4⟩, ⟨2,2,3,3⟩, ⟨2,2,4,2⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨2,4,2,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨3,5,1,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩] else
  if u = ⟨1,2,3,4⟩ then [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,1,5,3⟩, ⟨1,2,3,4⟩, ⟨2,1,3,4⟩, ⟨3,5,1,1⟩] else
  if u = ⟨1,2,4,3⟩ then [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,1,5,3⟩, ⟨1,2,4,3⟩, ⟨2,1,4,3⟩, ⟨3,5,1,1⟩] else
  if u = ⟨1,3,3,3⟩ then [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,1,5,3⟩] else
  if u = ⟨2,1,3,4⟩ then [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,1,5,3⟩, ⟨3,5,1,1⟩] else
  if u = ⟨2,1,4,3⟩ then [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,1,5,3⟩, ⟨3,5,1,1⟩] else
  if u = ⟨2,2,2,4⟩ then [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,1,5,3⟩, ⟨3,5,1,1⟩] else
  if u = ⟨2,2,3,3⟩ then [⟨1,1,3,5⟩, ⟨1,1,5,3⟩] else
  if u = ⟨2,2,4,2⟩ then [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,1,5,3⟩, ⟨3,5,1,1⟩] else
  if u = ⟨2,3,2,3⟩ then [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,1,5,3⟩] else
  if u = ⟨2,3,3,2⟩ then [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,1,5,3⟩] else
  if u = ⟨2,4,2,2⟩ then [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,1,5,3⟩, ⟨1,2,3,4⟩, ⟨1,2,4,3⟩] else
  if u = ⟨3,1,3,3⟩ then [⟨1,1,3,5⟩, ⟨1,1,5,3⟩] else
  if u = ⟨3,2,2,3⟩ then [⟨1,1,3,5⟩, ⟨1,1,5,3⟩] else
  if u = ⟨3,2,3,2⟩ then [⟨1,1,3,5⟩, ⟨1,1,5,3⟩] else
  if u = ⟨3,3,1,3⟩ then [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,1,5,3⟩] else
  if u = ⟨3,3,2,2⟩ then [⟨1,1,3,5⟩, ⟨1,1,5,3⟩] else
  if u = ⟨3,3,3,1⟩ then [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,1,5,3⟩] else
  if u = ⟨3,4,1,2⟩ then [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,1,5,3⟩, ⟨1,2,3,4⟩] else
  if u = ⟨3,4,2,1⟩ then [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,1,5,3⟩, ⟨1,2,4,3⟩] else
  if u = ⟨3,5,1,1⟩ then [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,1,5,3⟩, ⟨1,2,3,4⟩, ⟨1,2,4,3⟩, ⟨1,3,3,3⟩, ⟨2,1,3,4⟩, ⟨2,1,4,3⟩, ⟨2,2,2,4⟩, ⟨2,2,4,2⟩] else
  if u = ⟨4,2,2,2⟩ then [⟨1,1,3,5⟩, ⟨1,1,5,3⟩] else
  if u = ⟨4,3,1,2⟩ then [⟨1,1,3,5⟩, ⟨1,1,5,3⟩] else
  if u = ⟨4,3,2,1⟩ then [⟨1,1,3,5⟩, ⟨1,1,5,3⟩] else
  if u = ⟨4,4,1,1⟩ then [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,1,5,3⟩] else
  if u = ⟨5,3,1,1⟩ then [⟨1,1,3,5⟩, ⟨1,1,5,3⟩] else
  []

theorem initial2466 (h : Branch ⟨2,4,6,6⟩ u v x) : x ∈ at2466 u := by
  have m := (members h).1
  simp only [incidences,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact admits24661135 h
  · exact admits24661144 h
  · exact admits24661153 h
  · exact admits24661234 h
  · exact admits24661243 h
  · exact admits24661333 h
  · exact admits24662134 h
  · exact admits24662143 h
  · exact admits24662224 h
  · exact admits24662233 h
  · exact admits24662242 h
  · exact admits24662323 h
  · exact admits24662332 h
  · exact admits24662422 h
  · exact admits24663133 h
  · exact admits24663223 h
  · exact admits24663232 h
  · exact admits24663313 h
  · exact admits24663322 h
  · exact admits24663331 h
  · exact admits24663412 h
  · exact admits24663421 h
  · exact admits24663511 h
  · exact admits24664222 h
  · exact admits24664312 h
  · exact admits24664321 h
  · exact admits24664411 h
  · exact admits24665311 h

end NDCSGeneral.Q3.After
