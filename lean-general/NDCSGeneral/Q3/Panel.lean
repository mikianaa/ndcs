import NDCSGeneral.Q3.WordTree

namespace NDCSGeneral.Q3.Eleven
open DP Sieve Three Grid Twenty Pure Tail After Next
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

structure Root where
  x : Vec
  v : Vec
  tree : Shape
  deriving DecidableEq

def Root.key (p : Root) := (p.x,p.v)
def domain (r u : Vec) :=
  incidences.flatMap fun x => (Ten.left r u x).map fun v => (x,v)

def aligned (r u : Vec) (L : List Root) :=
  L.map Root.key = domain r u ∧ (L.map Root.key).Nodup

instance (r u : Vec) (L : List Root) : Decidable (aligned r u L) := by
  unfold aligned; infer_instance

theorem roots_unique {L : List Root} (nd : (L.map Root.key).Nodup)
    {a b : Root} (x : a ∈ L) (y : b ∈ L) (eq : a.key = b.key) : a = b := by
  induction L with
  | nil => contradiction
  | cons p P ih =>
    rw [List.map_cons,List.nodup_cons] at nd
    rcases List.mem_cons.mp x with rfl|m <;> rcases List.mem_cons.mp y with rfl|n
    · rfl
    · exact (nd.1 (List.mem_map.mpr ⟨_,n,eq.symm⟩)).elim
    · exact (nd.1 (List.mem_map.mpr ⟨_,m,eq⟩)).elim
    exact ih nd.2 m n

theorem index_root {r u v x : Vec} {L : List Root} (h : aligned r u L)
    (hx : x ∈ incidences) (hv : v ∈ Ten.left r u x) :
    ∃ P, Root.mk x v P ∈ L ∧ ∀ Q, Root.mk x v Q ∈ L → P = Q := by
  have m : (x,v) ∈ L.map Root.key := by
    rw [h.1]; exact List.mem_flatMap.mpr ⟨x,hx,List.mem_map.mpr ⟨v,hv,rfl⟩⟩
  obtain ⟨⟨i,j,P⟩,y,e⟩ := List.mem_map.mp m
  change (i,j)=(x,v) at e
  cases e
  exact ⟨P,y,fun _ n => congrArg Root.tree (roots_unique h.2 y n rfl)⟩

def volume (d : Cut) :=
  (if d.a.isSome then 1 else 28) * (if d.b.isSome then 1 else 28) *
    (if d.c.isSome then 1 else 28)

def countLeaves (P : Shape) :=
  ((leaves P).length,tally (leaves P) volume)

def totals : List Root → Nat × Nat
  | [] => (0,0)
  | b::L => let a := countLeaves b.tree
            let c := totals L
            (a.1+c.1,a.2+c.2)

theorem alphabet : incidences.length = 28 ∧ incidences.Nodup := by decide +kernel

structure Claim where
  u : Vec
  v : Vec
  x : Vec
  d : Cut
  deriving DecidableEq

def Claim.killed (r : Vec) (q : Claim) := Dead r q.u q.v q.x q.d.a q.d.b q.d.c

def poolAt (u : Vec) (L : List Root) : List Claim :=
  L.flatMap fun p => (leaves p.tree).map fun d => ⟨u,p.v,p.x,d⟩

theorem index_claim {r u v x y z t : Vec} {L : List Root} (h : aligned r u L)
    (p : Ten.Pending r u v x y z t) :
    ∃ d, Claim.mk u v x d ∈ poolAt u L ∧ accepts d y z t ∧
      ∀ e, Claim.mk u v x e ∈ poolAt u L → accepts e y z t → d = e := by
  obtain ⟨_,_,hv,hx,hy,hz,ht,_⟩ := p
  obtain ⟨P,m,only⟩ := index_root h hx hv
  have e := (exact_partition P hy hz ht).mpr rfl
  refine ⟨_,List.mem_flatMap.mpr ⟨_,m,List.mem_map.mpr ⟨_,e.1,rfl⟩⟩,e.2,?_⟩
  intro d k a
  obtain ⟨⟨i,j,Q⟩,b,l⟩ := List.mem_flatMap.mp k
  obtain ⟨f,n,q⟩ := List.mem_map.mp l
  change Claim.mk u j i f = _ at q
  cases q
  have eq := only Q b
  subst Q
  exact ((exact_partition P hy hz ht).mp ⟨n,a⟩).symm

end NDCSGeneral.Q3.Eleven
