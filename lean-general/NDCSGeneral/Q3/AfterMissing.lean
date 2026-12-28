import NDCSGeneral.Q3.AfterLoose

namespace NDCSGeneral.Q3.After
open Grid Twenty Pure DP Sieve Three Cells

variable {s : Family} {b : Int} {N : Nat} {P : Board} {F G : Choice} {r u v x : Vec}

theorem all_small (cov : Covers s) (cl : Clean s) (hb : Parity s b) (h : AtFive s b)
    (lim : Bound s N) (live : Valid s b P) (empty : Vacant s b P)
    (small : ∀ n, ∀ e ∈ coords, e (allocate F G n) ≤ 5)
    (dom : ∀ n, below (raw s b P n) (allocate F G n)) : AllNeed (actual s b P) F G N := by
  have cell {i : Cell} (hi : i ∈ [P.a,P.b,P.c,P.d]) (e : Coord) (mem : e ∈ coords)
      (cap : ∀ n, size s b i n ≤ e (allocate F G n)) :
      Need (6-Cells.col s b i.row i.col 7) (midway F G e) N := by
    have l : Cells.col s b i.row i.col 7 ≤ 4 :=
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (bit_le _) (bit_le _)) (bit_le _)) (bit_le _)
    have a := raw_bound (i := i) (empty i hi) 7
    unfold plain at a
    apply visible_need (i := i) cov cl hb h (live i hi) lim
    · intro n; simpa only [allocate,mid_coord e mem,midway] using cap n
    · intro n
      have k := small n e mem
      rw [allocate,mid_coord e mem] at k
      exact k
    · omega
    omega
  exact ⟨cell (i := P.a) (by simp) Vec.a (by simp [coords]) (fun n => dom n Vec.a (by simp [coords])),
    cell (i := P.b) (by simp) Vec.b (by simp [coords]) (fun n => dom n Vec.b (by simp [coords])),
    cell (i := P.c) (by simp) Vec.c (by simp [coords]) (fun n => dom n Vec.c (by simp [coords])),
    cell (i := P.d) (by simp) Vec.d (by simp [coords]) (fun n => dom n Vec.d (by simp [coords]))⟩


def drop1 (x : Vec) : Vec := ⟨x.a-1,x.b-1,x.c-1,x.d-1⟩
def cut (k : Nat) (x : Vec) (F : Choice) : Choice := fun n => if n = k then drop1 x else F n

theorem drop_coord (u : Vec) (e : Coord) (m : e ∈ coords) : e (drop1 u) = e u - 1 := by
  simp only [coords,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl <;> rfl

theorem drop_rotate {σ : Vec → Vec} (m : σ ∈ rotations) (u : Vec) :
    σ (drop1 u) = drop1 (σ u) := by
  simp only [rotations,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem lost (cov : Covers s) (cl : Clean s) (hb : Parity s b) (h : AtFive s b)
    (lim : Bound s N) (live : Valid s b P) (empty : Vacant s b P)
    (hf : Allowed false F) (hg : Allowed false G) (pad : Padded s b P F G)
    {k : Nat} (small : k ≤ 13) (no : ¬s.mem k) :
    let a := allocate F G k
    let I := cut k a F
    let J := cut k a G
    Late I ∧ Late J ∧ AllNeed (actual s b P) I J N := by
  intro a I J
  have eq (n) : allocate I J n = if n = k then drop1 a else allocate F G n := by
    by_cases l : n = k <;> simp [allocate,I,J,cut,l,mid_self]
  refine ⟨fun n l _ => by simpa [I,cut,show n ≠ k by omega] using hf n,
    fun n l _ => by simpa [J,cut,show n ≠ k by omega] using hg n,
    all_small cov cl hb h lim live empty ?_ ?_⟩
  · intro n e m
    have t : e (allocate F G n) ≤ 5 := (tiny e m (hf n) (hg n)).2
    rw [eq]; split
    · next z => subst n; rw [drop_coord _ _ m]; exact Nat.le_trans (Nat.sub_le ..) t
    exact t
  intro n e m
  have t := raw_padded empty pad n e m
  rw [eq]; split
  · next z =>
    subst n
    simp [bit,no] at t
    rw [drop_coord _ _ m]; unfold a; omega
  exact Nat.le_trans (Nat.le_add_right ..) t

theorem repad {k : Nat} (empty : Vacant s b P) (pad : Padded s b P F G) (no : ¬s.mem k)
    (l : Relax (allocate F G k) u) : below (raw s b P k) u := by
  intro e m
  have t := raw_padded empty pad k e m
  simp [bit,no] at t
  have z : e (allocate F G k) ≤ e u + 1 := by
    simp only [coords,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl
    · exact l.1
    · exact l.2.1
    · exact l.2.2.1
    exact l.2.2.2
  omega

def Missing11 (r u v x : Vec) :=
  Branch r u v x ∧ Loose r (drop1 u) v x ∧
  ∀ y ∈ incidences, Relax u y → Branch r y v x

theorem move11 {σ : Vec → Vec} (m : σ ∈ rotations) (h : Missing11 r u v x) :
    Missing11 (σ r) (σ u) (σ v) (σ x) := by
  refine ⟨rotate m h.1,by rw [←drop_rotate m]; exact loose_rotate m h.2.1,?_⟩
  intro y hy rel
  obtain ⟨a,rfl,t⟩ := relax_rotate m rel
  exact rotate m (h.2.2 _ (inc_back m hy) t)

theorem miss11 (cov : Covers s) (cl : Clean s) (hb : Parity s b) (h : AtFive s b)
    (lim : Bound s N) (live : Valid s b P) (empty : Vacant s b P)
    (hf : Allowed false F) (hg : Allowed false G) (pad : Padded s b P F G)
    (orig : Branch (actual s b P) (allocate F G 11) (allocate F G 77) (allocate F G 13))
    (no : ¬s.mem 11) : Missing11 (actual s b P) (allocate F G 11) (allocate F G 77) (allocate F G 13) := by
  obtain ⟨a,g,k⟩ := lost cov cl hb h lim live empty hf hg pad (by decide) no
  refine ⟨orig,⟨_,_,N,a,g,?_,?_,?_,k⟩,?_⟩
  · simp [allocate,cut,mid_self]
  · rfl
  · simp [allocate,cut]
  intro y hy rel
  have dom (j : Nat) : below (raw s b P j) (allocate F G j) :=
    fun e he => Nat.le_trans (Nat.le_add_right ..) (raw_padded empty pad j e he)
  exact complete cov cl hb h lim live empty hf hg pad
    _ hy (repad empty pad no rel)
    _ (members orig).2.1 (dom 77)
    _ (members orig).2.2 (dom 13)

def Missing13 (r u v x : Vec) :=
  Branch r u v x ∧ Loose r u v (drop1 x) ∧
  ∀ y ∈ incidences, Relax x y → Branch r u v y

theorem move13 {σ : Vec → Vec} (m : σ ∈ rotations) (h : Missing13 r u v x) :
    Missing13 (σ r) (σ u) (σ v) (σ x) := by
  refine ⟨rotate m h.1,by rw [←drop_rotate m]; exact loose_rotate m h.2.1,?_⟩
  intro y hy rel
  obtain ⟨a,rfl,t⟩ := relax_rotate m rel
  exact rotate m (h.2.2 _ (inc_back m hy) t)

theorem miss13 (cov : Covers s) (cl : Clean s) (hb : Parity s b) (h : AtFive s b)
    (lim : Bound s N) (live : Valid s b P) (empty : Vacant s b P)
    (hf : Allowed false F) (hg : Allowed false G) (pad : Padded s b P F G)
    (orig : Branch (actual s b P) (allocate F G 11) (allocate F G 77) (allocate F G 13))
    (no : ¬s.mem 13) : Missing13 (actual s b P) (allocate F G 11) (allocate F G 77) (allocate F G 13) := by
  obtain ⟨a,g,k⟩ := lost cov cl hb h lim live empty hf hg pad (by decide) no
  refine ⟨orig,⟨_,_,N,a,g,?_,?_,?_,k⟩,?_⟩
  · simp [allocate,cut]
  · rfl
  · simp [allocate,cut,mid_self]
  intro y hy rel
  have dom (j : Nat) : below (raw s b P j) (allocate F G j) :=
    fun e he => Nat.le_trans (Nat.le_add_right ..) (raw_padded empty pad j e he)
  exact complete cov cl hb h lim live empty hf hg pad
    _ (members orig).1 (dom 11)
    _ (members orig).2.1 (dom 77)
    _ hy (repad empty pad no rel)

end NDCSGeneral.Q3.After
