import NDCSGeneral.Q3.GridSplit
import NDCSGeneral.Q3.PureJoin
import NDCSGeneral.Q3.PureSmall

namespace NDCSGeneral.Q3.Grid
open DP Sieve Three
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

def Blank (r : Vec) := ∀ F G M, Allowed false F → Allowed false G → Demand r F G M → False

theorem blank_price {r : Vec} (h : Cheap false r) : Blank r :=
  fun _ _ _ hf hg d => cannot_pay hf hg d h

def swap2301 (x : Vec) : Vec := ⟨x.c,x.d,x.a,x.b⟩

theorem perm2301 (r : Vec) (h : Blank (swap2301 r)) : Blank r := by
  have e : ∀ x ∈ options false, swap2301 x ∈ options false := by decide +kernel
  intro F G M f g d
  obtain ⟨a,b,c,z⟩ := d
  exact h (fun i => swap2301 (F i)) (fun i => swap2301 (G i)) M
    (fun i => e _ (f i)) (fun i => e _ (g i)) ⟨c,z,a,b⟩

def swap0132 (x : Vec) : Vec := ⟨x.a,x.b,x.d,x.c⟩

theorem perm0132 (r : Vec) (h : Blank (swap0132 r)) : Blank r := by
  have e : ∀ x ∈ options false, swap0132 x ∈ options false := by decide +kernel
  intro F G M f g d
  obtain ⟨a,b,c,z⟩ := d
  exact h (fun i => swap0132 (F i)) (fun i => swap0132 (G i)) M
    (fun i => e _ (f i)) (fun i => e _ (g i)) ⟨a,b,z,c⟩

def swap3201 (x : Vec) : Vec := ⟨x.d,x.c,x.a,x.b⟩

theorem perm3201 (r : Vec) (h : Blank (swap3201 r)) : Blank r := by
  have e : ∀ x ∈ options false, swap3201 x ∈ options false := by decide +kernel
  intro F G M f g d
  obtain ⟨a,b,c,z⟩ := d
  exact h (fun i => swap3201 (F i)) (fun i => swap3201 (G i)) M
    (fun i => e _ (f i)) (fun i => e _ (g i)) ⟨z,c,a,b⟩

def swap1023 (x : Vec) : Vec := ⟨x.b,x.a,x.c,x.d⟩

theorem perm1023 (r : Vec) (h : Blank (swap1023 r)) : Blank r := by
  have e : ∀ x ∈ options false, swap1023 x ∈ options false := by decide +kernel
  intro F G M f g d
  obtain ⟨a,b,c,z⟩ := d
  exact h (fun i => swap1023 (F i)) (fun i => swap1023 (G i)) M
    (fun i => e _ (f i)) (fun i => e _ (g i)) ⟨b,a,c,z⟩

def swap2310 (x : Vec) : Vec := ⟨x.c,x.d,x.b,x.a⟩

theorem perm2310 (r : Vec) (h : Blank (swap2310 r)) : Blank r := by
  have e : ∀ x ∈ options false, swap2310 x ∈ options false := by decide +kernel
  intro F G M f g d
  obtain ⟨a,b,c,z⟩ := d
  exact h (fun i => swap2310 (F i)) (fun i => swap2310 (G i)) M
    (fun i => e _ (f i)) (fun i => e _ (g i)) ⟨c,z,b,a⟩

def swap1032 (x : Vec) : Vec := ⟨x.b,x.a,x.d,x.c⟩

theorem perm1032 (r : Vec) (h : Blank (swap1032 r)) : Blank r := by
  have e : ∀ x ∈ options false, swap1032 x ∈ options false := by decide +kernel
  intro F G M f g d
  obtain ⟨a,b,c,z⟩ := d
  exact h (fun i => swap1032 (F i)) (fun i => swap1032 (G i)) M
    (fun i => e _ (f i)) (fun i => e _ (g i)) ⟨b,a,z,c⟩

def swap3210 (x : Vec) : Vec := ⟨x.d,x.c,x.b,x.a⟩

theorem perm3210 (r : Vec) (h : Blank (swap3210 r)) : Blank r := by
  have e : ∀ x ∈ options false, swap3210 x ∈ options false := by decide +kernel
  intro F G M f g d
  obtain ⟨a,b,c,z⟩ := d
  exact h (fun i => swap3210 (F i)) (fun i => swap3210 (G i)) M
    (fun i => e _ (f i)) (fun i => e _ (g i)) ⟨z,c,b,a⟩

def emptySevenList : List Vec := [⟨3,5,7,7⟩,
  ⟨4,4,7,7⟩,
  ⟨4,5,6,7⟩,
  ⟨4,5,7,6⟩,
  ⟨4,6,6,6⟩,
  ⟨5,3,7,7⟩,
  ⟨5,4,6,7⟩,
  ⟨5,4,7,6⟩,
  ⟨5,5,5,7⟩,
  ⟨5,5,6,6⟩,
  ⟨5,5,7,5⟩,
  ⟨5,6,5,6⟩,
  ⟨5,6,6,5⟩,
  ⟨5,7,5,5⟩,
  ⟨6,4,6,6⟩,
  ⟨6,5,5,6⟩,
  ⟨6,5,6,5⟩,
  ⟨6,6,4,6⟩,
  ⟨6,6,5,5⟩,
  ⟨6,6,6,4⟩,
  ⟨6,7,4,5⟩,
  ⟨6,7,5,4⟩,
  ⟨7,5,5,5⟩,
  ⟨7,6,4,5⟩,
  ⟨7,6,5,4⟩,
  ⟨7,7,3,5⟩,
  ⟨7,7,4,4⟩,
  ⟨7,7,5,3⟩]

theorem emptySeven_blank {r : Vec} (m : r ∈ emptySevenList) : Blank r := by
  simp only [emptySevenList,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (blank_price pure3577)
  · exact (blank_price pure4477)
  · exact (blank_price pure4567)
  · exact perm0132 ⟨4,5,7,6⟩ (blank_price pure4567)
  · exact (blank_price pure4666)
  · exact perm1023 ⟨5,3,7,7⟩ (blank_price pure3577)
  · exact perm1023 ⟨5,4,6,7⟩ (blank_price pure4567)
  · exact perm1032 ⟨5,4,7,6⟩ (blank_price pure4567)
  · exact (blank_price pure5557)
  · exact (blank_price pure5566)
  · exact perm0132 ⟨5,5,7,5⟩ (blank_price pure5557)
  · exact (blank_price pure5656)
  · exact perm0132 ⟨5,6,6,5⟩ (blank_price pure5656)
  · exact perm2301 ⟨5,7,5,5⟩ (blank_price pure5557)
  · exact perm1023 ⟨6,4,6,6⟩ (blank_price pure4666)
  · exact perm1023 ⟨6,5,5,6⟩ (blank_price pure5656)
  · exact perm1032 ⟨6,5,6,5⟩ (blank_price pure5656)
  · exact perm2301 ⟨6,6,4,6⟩ (blank_price pure4666)
  · exact perm2301 ⟨6,6,5,5⟩ (blank_price pure5566)
  · exact perm3201 ⟨6,6,6,4⟩ (blank_price pure4666)
  · exact perm2301 ⟨6,7,4,5⟩ (blank_price pure4567)
  · exact perm3201 ⟨6,7,5,4⟩ (blank_price pure4567)
  · exact perm2310 ⟨7,5,5,5⟩ (blank_price pure5557)
  · exact perm2310 ⟨7,6,4,5⟩ (blank_price pure4567)
  · exact perm3210 ⟨7,6,5,4⟩ (blank_price pure4567)
  · exact perm2301 ⟨7,7,3,5⟩ (blank_price pure3577)
  · exact perm2301 ⟨7,7,4,4⟩ (blank_price pure4477)
  · exact perm3201 ⟨7,7,5,3⟩ (blank_price pure3577)

def liftOne (x : Vec) : Vec := ⟨x.a+1,x.b+1,x.c+1,x.d+1⟩

theorem empty_cases : ∀ x ∈ options false, ∀ y ∈ options false,
    liftOne (remain x y) ∈ emptySevenList := by decide +kernel

end NDCSGeneral.Q3.Grid
