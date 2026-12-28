import NDCSGeneral.Q3.AfterVisible

namespace NDCSGeneral.Q3.After
open Grid Twenty Pure DP Sieve Three Cells

variable {s : Family} {b : Int} {N : Nat} {P : Board} {F G : Choice}

theorem realize : ∀ u ∈ incidences, ∃ x ∈ options false, ∃ y ∈ options false, mid x y = u := by
  decide +kernel

theorem raw_padded (empty : Vacant s b P) (pad : Padded s b P F G)
    (n : Nat) (e : Coord) (he : e ∈ coords) :
    e (raw s b P n) + (1-bit (s.mem n)) ≤ e (allocate F G n) := by
  have h (i : Cell) (hi : i ∈ [P.a,P.b,P.c,P.d]) := raw_bound (i := i) (empty i hi) n
  rw [allocate,mid_coord e he]
  simp only [coords,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl|rfl|rfl|rfl
  · exact Nat.le_trans (h P.a (by simp)) (pad n).1
  · exact Nat.le_trans (h P.b (by simp)) (pad n).2.1
  · exact Nat.le_trans (h P.c (by simp)) (pad n).2.2.1
  exact Nat.le_trans (h P.d (by simp)) (pad n).2.2.2

def put (F : Choice) (i j k : Vec) : Choice :=
  fun n => if n = 11 then i else if n = 77 then j else if n = 13 then k else F n

theorem put_allowed (hf : Allowed false F) {i j k : Vec} (hi : i ∈ options false)
    (hj : j ∈ options false) (hk : k ∈ options false) : Allowed false (put F i j k) := by
  intro n; unfold put; split; assumption; split; assumption; split; assumption; exact hf n

def AllBranches (r a c d : Vec) : Prop :=
  ∀ u ∈ incidences, below a u → ∀ v ∈ incidences, below c v →
    ∀ x ∈ incidences, below d x → Branch r u v x

theorem complete (cov : Covers s) (cl : Clean s) (hb : Parity s b) (h : AtFive s b)
    (lim : Bound s N) (live : Valid s b P) (empty : Vacant s b P)
    (hf : Allowed false F) (hg : Allowed false G) (pad : Padded s b P F G) :
    AllBranches (actual s b P) (raw s b P 11) (raw s b P 77) (raw s b P 13) := by
  intro u hu lu v hv lv x hx lx
  obtain ⟨a,ha,g,hg',rfl⟩ := realize _ hu
  obtain ⟨c,hc,i,hi,rfl⟩ := realize _ hv
  obtain ⟨d,hd,j,hj,rfl⟩ := realize _ hx
  have left := put_allowed hf ha hc hd
  have right := put_allowed hg hg' hi hj
  refine ⟨_,_,N,left,right,rfl,rfl,rfl,all_visible cov cl hb h lim live empty left right ?_⟩
  intro n
  by_cases z : n = 11
  · subst n; exact lu
  by_cases y : n = 77
  · subst n; exact lv
  by_cases t : n = 13
  · subst n; exact lx
  simp only [allocate,put,if_neg z,if_neg y,if_neg t]
  intro e he
  exact Nat.le_trans (Nat.le_add_right ..) (raw_padded empty pad n e he)

end NDCSGeneral.Q3.After
