import NDCSGeneral.Q3.Final13
namespace NDCSGeneral.Q3.Fourteen
open DP Sieve Three Grid Twenty Pure Tail After Next Eleven
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

def weave : Nat → Nat → List Claim → List Claim → List Claim
  | 0, _, _, _ => []
  | n+1, k, A, B =>
    if k%2 = 0 then
      match A with
      | [] => []
      | a::L => a :: weave n (k/2) L B
    else
      match B with
      | [] => []
      | b::L => b :: weave n (k/2) A L

variable {r : Vec} {A B : List Claim}

theorem woven (n k : Nat) (a : Settled r A) (b : Settled r B) :
    Settled r (weave n k A B) := by
  induction n generalizing A B k with
  | zero => exact settle_nil
  | succ n ih =>
    rw [weave.eq_def]
    dsimp only
    split
    · cases A with
      | nil => exact settle_nil
      | cons v L =>
        exact settle_one (a _ (by simp)) (ih _ (fun _ m => a _ (List.mem_cons_of_mem _ m)) b)
    cases B with
    | nil => exact settle_nil
    | cons v L =>
      exact settle_one (b _ (by simp)) (ih _ a (fun _ m => b _ (List.mem_cons_of_mem _ m)))

def restrictTo (L : List Claim) (u x : Vec) :=
  L.filter fun q => q.u == u && q.x == x

theorem restricted (u x : Vec) (a : Settled r A) :
    Settled r (restrictTo A u x) := fun _ m => a _ (List.mem_filter.mp m).1

def slice (u x : Vec) := restrictTo (poolAt u (row2466 u)) u x

theorem in_slice {u v x : Vec} {d : Cut}
    (m : Claim.mk u v x d ∈ poolAt u (row2466 u)) :
    Claim.mk u v x d ∈ slice u x := by
  exact List.mem_filter.mpr ⟨m,by simp⟩

def book (u : Vec) := poolAt u (row2466 u)

theorem compare_books (h : A == B) (a : Settled r A) : Settled r B :=
  (eq_of_beq h) ▸ a

end NDCSGeneral.Q3.Fourteen
