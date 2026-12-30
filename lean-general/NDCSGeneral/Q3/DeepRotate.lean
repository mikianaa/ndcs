import NDCSGeneral.Q3.DeepBranch

namespace NDCSGeneral.Q3.Deep
open Grid Twenty Pure After

variable {r : Vec} {J : Choice} {s : Family} {b : Int}
set_option maxHeartbeats 3000000

def Full (r : Vec) (J : Choice) :=
  ∃ F G M, Allowed false F ∧ Allowed false G ∧ allocate F G = J ∧ AllNeed r F G M

theorem simultaneous {σ : Vec → Vec} (m : σ ∈ rotations) (h : Full r J) :
    Full (σ r) (fun n => σ (J n)) := by
  obtain ⟨F,G,M,hf,hg,rfl,h⟩ := h
  have opt : ∀ z ∈ options false, σ z ∈ options false := by
    simp only [rotations,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  refine ⟨fun n => σ (F n),fun n => σ (G n),M,
    fun n => opt _ (hf n),fun n => opt _ (hg n),?_⟩
  obtain ⟨a,b,c,d⟩ := h
  simp only [rotations,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨rfl,a,b,c,d⟩
  · exact ⟨rfl,a,b,d,c⟩
  · exact ⟨rfl,b,a,c,d⟩
  · exact ⟨rfl,b,a,d,c⟩
  · exact ⟨rfl,c,d,a,b⟩
  · exact ⟨rfl,c,d,b,a⟩
  · exact ⟨rfl,d,c,a,b⟩
  · exact ⟨rfl,d,c,b,a⟩

def FitsBoard (r : Vec) (A : Choice) :=
  ∀ J : Choice, (∀ n, J n ∈ incidences) → (∀ n, below (A n) (J n)) →
    ∀ σ ∈ rotations, Eight.Listed (σ r) (σ (J 11)) (σ (J 77)) (σ (J 13)) ∧
      DeepTest (σ r) (fun n => σ (J n))

theorem universal {P : Board} {N : Nat}
    (cov : Covers s) (cl : Clean s) (hb : Parity s b) (h : AtFive s b)
    (lim : Bound s N) (live : Valid s b P) (empty : Vacant s b P) :
    FitsBoard (actual s b P) (raw s b P) := by
  intro J mem dom σ m
  have choice (n : Nat) : ∃ t : Vec × Vec, t.1 ∈ options false ∧ t.2 ∈ options false ∧
      mid t.1 t.2 = J n := by
    obtain ⟨x,hx,y,hy,u⟩ := realize _ (mem n)
    exact ⟨(x,y),hx,hy,u⟩
  let F := fun n => (choice n).choose.1
  let G := fun n => (choice n).choose.2
  have f : Allowed false F := fun n => (choice n).choose_spec.1
  have g : Allowed false G := fun n => (choice n).choose_spec.2.1
  have eq : allocate F G = J := funext fun n => (choice n).choose_spec.2.2
  have orig : Full (actual s b P) J :=
    ⟨F,G,N,f,g,eq,all_visible cov cl hb h lim live empty f g (by rw [eq]; exact dom)⟩
  obtain ⟨U,V,M,u,v,e,k⟩ := simultaneous m orig
  have atn (n : Nat) : allocate U V n = σ (J n) := congrFun e n
  exact ⟨Eight.listed_all ⟨U,V,M,u,v,atn _,atn _,atn _,k⟩,e ▸ test u v k⟩

def Extend (A : Choice) :=
  ∀ S : List Nat, ∀ J : Choice, (∀ n ∈ S, J n ∈ incidences ∧ below (A n) (J n)) →
    ∃ K : Choice, (∀ n, K n ∈ incidences) ∧ (∀ n, below (A n) (K n)) ∧
      ∀ n ∈ S, K n = J n

def Live (s : Family) (b : Int) :=
  ∃ c d, let P := board (s.a 15) (s.a 30) c d d
         let r := actual s b P
         let A := raw s b P
         c%5 ≠ d%5 ∧ Valid s b P ∧ Literal s b P ∧ Pure.Losses s b P ∧ Needed s b P ∧
         (∃ σ ∈ rotations, Eight.Two (σ r)) ∧ A 77 ≠ zeroW ∧
         Extend A ∧ FitsBoard r A

theorem live (cov : Covers s) (cl : Clean s) (core : SixCore s b)
    (ne : s.a 15%3 ≠ s.a 30%3) (h : Eight.Restricted s b) : Live s b := by
  obtain ⟨_,_,_,_,_,_,_,c,d,cd,val,lit,el,need,t,nn,_,F,G,M,hf,hg,p,lim,_⟩ := h
  have off := split_empty cl core ne val
  refine ⟨c,d,cd,val,lit,el,need,t,nn,?_,
    universal cov cl core.2.2.1 core.2.2.2.1 lim val off⟩
  intro S J ok
  refine ⟨fun n => if n ∈ S then J n else allocate F G n,?_,?_,?_⟩
  · intro n
    dsimp only
    split
    · exact (ok _ ‹_›).1
    exact incidences_ok _ (hf n) _ (hg n)
  · intro n
    dsimp only
    split
    · exact (ok _ ‹_›).2
    exact fun e he => Nat.le_trans (Nat.le_add_right ..) (raw_padded off p n e he)
  exact fun n a => if_pos a

end NDCSGeneral.Q3.Deep
