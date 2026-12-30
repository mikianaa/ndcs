import NDCSGeneral.Q3.TreeCount
namespace NDCSGeneral.Q3.Eleven
open DP Sieve Three Grid Twenty Pure Tail After Next
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

def Settled (r : Vec) (L : List Claim) := ∀ q ∈ L, Claim.killed r q

theorem settle_nil {r : Vec} : Settled r [] := by simp [Settled]
theorem settle_one {r : Vec} {L : List Claim} {q : Claim}
    (h : Claim.killed r q) (t : Settled r L) : Settled r (q::L) := by
  intro i m
  rcases List.mem_cons.mp m with rfl|m
  · exact h
  exact t _ m

theorem settle_cat {r : Vec} {L T : List Claim} (a : Settled r L) (b : Settled r T) :
    Settled r (L++T) := fun i m => (List.mem_append.mp m).elim (a i) (b i)

def book3366 := incidences.flatMap (fun u => poolAt u (row3366 u))

def Corner (u v x y z t : Vec) (q : Claim) :=
  q ∈ poolAt u (row2466 u) ∧ q.u = u ∧ q.v = v ∧ q.x = x ∧ accepts q.d y z t

def Leftover (D : List Claim) (u v x y z t : Vec) :=
  Ten.Pending ⟨2,4,6,6⟩ u v x y z t ∧
  ∃ d, Corner u v x y z t ⟨u,v,x,d⟩ ∧ Claim.mk u v x d ∉ D

theorem shrink {r u v x y z t : Vec} {D : List Claim}
    (a : Settled ⟨3,3,6,6⟩ book3366) (b : Settled ⟨2,4,6,6⟩ D)
    (h : Ten.Pending r u v x y z t) :
    r = ⟨2,4,6,6⟩ ∧ Leftover D u v x y z t := by
  obtain ⟨d,m,g,_⟩ := partition h
  have bad : ¬Claim.killed r ⟨u,v,x,d⟩ := fun k => k y z t g.1 g.2.1 g.2.2 h
  rcases h.1 with eq|eq
  · subst r
    exact ⟨rfl,h,d,⟨m,rfl,rfl,rfl,g⟩,fun k => bad (b _ k)⟩
  subst r
  exact False.elim (bad (a _ (List.mem_flatMap.mpr ⟨u,h.2.1,m⟩)))

def inside (q : Claim) :=
  (row2466 q.u).any fun p => p.x == q.x && p.v == q.v && (leaves p.tree).contains q.d

theorem inside_ok {q : Claim} (h : inside q) : q ∈ poolAt q.u (row2466 q.u) := by
  obtain ⟨p,m,e⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem] at e
  exact List.mem_flatMap.mpr ⟨p,m,List.mem_map.mpr ⟨q.d,e.2,by rw [e.1.1,e.1.2]⟩⟩

def tag (x : Option Vec) := match x with
  | none => 0
  | some v => label v

def serial (q : Claim) :=
  (((((label q.u*10000+label q.x)*10000+label q.v)*10000+tag q.d.a)*10000+tag q.d.b)*10000+tag q.d.c)

def increasing : Nat → List Claim → Bool
  | _, [] => true
  | n, x::L => decide (n < serial x) && increasing (serial x) L

theorem no_repeats {L : List Claim} {n : Nat} (h : increasing n L) :
    L.Nodup ∧ ∀ q ∈ L, n < serial q := by
  induction L generalizing n with
  | nil => simp
  | cons x L ih =>
    simp only [increasing,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨nd,e⟩ := ih h.2
    refine ⟨List.nodup_cons.mpr ⟨fun m => Nat.lt_irrefl _ (e _ m),nd⟩,?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl|m
    · exact h.1
    exact Nat.lt_trans h.1 (e _ m)

end NDCSGeneral.Q3.Eleven
