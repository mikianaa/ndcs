import NDCSGeneral.Q3.ExtraClear

namespace NDCSGeneral.Q3.Thirteen
open Eleven
open DP Sieve Three Grid Twenty Pure Tail After Next
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option maxHeartbeats 40000000
set_option maxRecDepth 60000
theorem gathered13 : Shut (⟨1,1,3,5⟩,⟨4,2,2,2⟩,⟨3,4,1,2⟩) := by
  intro y z t h j k
  change y ∈ incidences at h
  simp only [incidences,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact dead8862 _ _ _ rfl j k
  · exact dead6813 _ _ _ rfl j k
  · exact dead7795 _ _ _ rfl j k
  · exact dead4351 _ _ _ rfl j k
  · exact dead9487 _ _ _ rfl j k
  · exact dead12160 _ _ _ rfl j k
  · exact dead4605 _ _ _ rfl j k
  · exact dead12434 _ _ _ rfl j k
  · exact dead13251 _ _ _ rfl j k
  · exact dead13998 _ _ _ rfl j k
  · exact dead10632 _ _ _ rfl j k
  · exact dead16441 _ _ _ rfl j k
  · exact dead15826 _ _ _ rfl j k
  · exact dead15788 _ _ _ rfl j k
  · exact dead13512 _ _ _ rfl j k
  · exact dead16646 _ _ _ rfl j k
  · exact dead16688 _ _ _ rfl j k
  · exact dead16620 _ _ _ rfl j k
  · exact dead16756 _ _ _ rfl j k
  · exact dead16113 _ _ _ rfl j k
  · exact dead16008 _ _ _ rfl j k
  · exact dead16082 _ _ _ rfl j k
  · exact dead12644 _ _ _ rfl j k
  · exact dead16864 _ _ _ rfl j k
  · exact dead16555 _ _ _ rfl j k
  · exact dead16594 _ _ _ rfl j k
  · exact dead15326 _ _ _ rfl j k
  · exact dead16231 _ _ _ rfl j k
theorem gathered15 : Shut (⟨1,1,3,5⟩,⟨4,2,2,2⟩,⟨4,4,1,1⟩) := by
  intro y z t h j k
  change y ∈ incidences at h
  simp only [incidences,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact dead4157 _ _ _ rfl j k
  · exact dead2756 _ _ _ rfl j k
  · exact dead3652 _ _ _ rfl j k
  · exact dead4478 _ _ _ rfl j k
  · exact dead5255 _ _ _ rfl j k
  · exact dead12266 _ _ _ rfl j k
  · exact dead4721 _ _ _ rfl j k
  · exact dead8495 _ _ _ rfl j k
  · exact dead13340 _ _ _ rfl j k
  · exact dead14086 _ _ _ rfl j k
  · exact dead6474 _ _ _ rfl j k
  · exact dead16462 _ _ _ rfl j k
  · exact dead15864 _ _ _ rfl j k
  · exact dead15824 _ _ _ rfl j k
  · exact dead13600 _ _ _ rfl j k
  · exact dead16658 _ _ _ rfl j k
  · exact dead16701 _ _ _ rfl j k
  · exact dead16633 _ _ _ rfl j k
  · exact dead16767 _ _ _ rfl j k
  · exact dead16140 _ _ _ rfl j k
  · exact dead16044 _ _ _ rfl j k
  · exact dead16110 _ _ _ rfl j k
  · exact dead12752 _ _ _ rfl j k
  · exact dead16869 _ _ _ rfl j k
  · exact dead16569 _ _ _ rfl j k
  · exact dead16612 _ _ _ rfl j k
  · exact dead15398 _ _ _ rfl j k
  · exact dead16256 _ _ _ rfl j k
def closedMore : List (Vec × Vec × Vec) := [
  (⟨1,1,3,5⟩,⟨1,2,3,4⟩,⟨3,4,1,2⟩),
  (⟨1,1,3,5⟩,⟨1,2,3,4⟩,⟨3,4,2,1⟩),
  (⟨1,1,3,5⟩,⟨1,2,3,4⟩,⟨4,4,1,1⟩),
  (⟨1,1,3,5⟩,⟨3,2,2,3⟩,⟨1,2,3,4⟩),
  (⟨1,1,3,5⟩,⟨3,2,2,3⟩,⟨1,2,4,3⟩),
  (⟨1,1,3,5⟩,⟨3,2,2,3⟩,⟨2,1,3,4⟩),
  (⟨1,1,3,5⟩,⟨3,2,2,3⟩,⟨2,1,4,3⟩),
  (⟨1,1,3,5⟩,⟨3,2,2,3⟩,⟨2,2,2,4⟩),
  (⟨1,1,3,5⟩,⟨3,2,2,3⟩,⟨2,2,4,2⟩),
  (⟨1,1,3,5⟩,⟨3,3,2,2⟩,⟨1,2,3,4⟩),
  (⟨1,1,3,5⟩,⟨3,3,2,2⟩,⟨2,1,3,4⟩),
  (⟨1,1,3,5⟩,⟨3,3,2,2⟩,⟨2,2,2,4⟩),
  (⟨1,1,3,5⟩,⟨4,2,2,2⟩,⟨2,4,2,2⟩),
  (⟨1,1,3,5⟩,⟨4,2,2,2⟩,⟨3,4,1,2⟩),
  (⟨1,1,3,5⟩,⟨4,2,2,2⟩,⟨3,4,2,1⟩),
  (⟨1,1,3,5⟩,⟨4,2,2,2⟩,⟨4,4,1,1⟩),
  (⟨1,1,3,5⟩,⟨4,3,2,1⟩,⟨1,2,3,4⟩),
  (⟨1,1,3,5⟩,⟨4,3,2,1⟩,⟨1,2,4,3⟩),
  (⟨1,1,3,5⟩,⟨4,3,2,1⟩,⟨2,1,3,4⟩),
  (⟨1,1,3,5⟩,⟨4,3,2,1⟩,⟨2,1,4,3⟩),
  (⟨1,1,3,5⟩,⟨4,3,2,1⟩,⟨2,2,2,4⟩),
  (⟨1,1,3,5⟩,⟨4,3,2,1⟩,⟨2,2,4,2⟩),
  (⟨3,5,1,1⟩,⟨3,5,1,1⟩,⟨1,2,3,4⟩),
  (⟨3,5,1,1⟩,⟨3,5,1,1⟩,⟨2,1,3,4⟩),
  (⟨3,5,1,1⟩,⟨3,5,1,1⟩,⟨2,2,2,4⟩)]
theorem more_ok : ClosedSet closedMore := by
  unfold closedMore
  apply close_cons
  · exact dead4995
  apply close_cons
  · exact dead5461
  apply close_cons
  · exact dead4480
  apply close_cons
  · exact dead5784
  apply close_cons
  · exact dead7223
  apply close_cons
  · exact dead8124
  apply close_cons
  · exact dead6504
  apply close_cons
  · exact dead9509
  apply close_cons
  · exact dead9029
  apply close_cons
  · exact dead5755
  apply close_cons
  · exact dead8687
  apply close_cons
  · exact dead9862
  apply close_cons
  · exact dead5639
  apply close_cons
  · exact gathered13
  apply close_cons
  · exact dead5970
  apply close_cons
  · exact gathered15
  apply close_cons
  · exact dead3954
  apply close_cons
  · exact dead7267
  apply close_cons
  · exact dead7605
  apply close_cons
  · exact dead6567
  apply close_cons
  · exact dead9092
  apply close_cons
  · exact dead8805
  apply close_cons
  · exact dead5112
  apply close_cons
  · exact dead5245
  apply close_cons
  · exact dead14078
  exact close_nil

def gone13 := Twelve.gone ++ closedMore
theorem gone_count : gone13.length = 241 ∧ gone13.Nodup := by decide +kernel
theorem open_only {u v x y z t : Vec} (h : Ten.Pending ⟨2,4,6,6⟩ u v x y z t) :
    (u,v,x) ∉ gone13 := by
  intro m
  have b := (List.mem_append.mp m).resolve_left (Twelve.open_only h)
  exact more_ok _ b y z t h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 h

def settled13 := Twelve.resolved ++ added
theorem settled_ok : Settled ⟨2,4,6,6⟩ settled13 := settle_cat Twelve.resolved_ok added_ok

end NDCSGeneral.Q3.Thirteen
