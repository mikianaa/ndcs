import NDCSGeneral.Q3.SevenRank
namespace NDCSGeneral.Q3.Eleven
open DP Sieve Three Forward Nine Ten
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000

variable {p q a b : Nat} {w u : Nat → Nat} {X Y : Trials}

theorem erase_cost (m : p ∈ X) (v : valid trial X) (w : Nat → Nat) :
    den trial X = (2*p-trial p) * den trial (X.erase p) ∧
    (2*p-trial p) * envelope trial w (X.erase p) [] ≤ envelope trial w X [] := by
  induction X generalizing w with
  | nil => simp at m
  | cons q X ih =>
    by_cases e : q = p
    · subst q
      rw [List.erase_cons_head,den,envelope]
      refine ⟨rfl,?_⟩
      have z := (envelope_order (v := w) (w := capacity w [p])
        (σ := trial) (τ := trial) (X := X)
        (fun i => Nat.le_add_right _ _) (fun _ _ => rfl) []).2
      rw [←Forward.pack,List.nil_append] at z
      have y := v p (by simp)
      have k := congrArg (fun d => d * envelope trial w X [])
        (show 2*p-trial p = 2+(2*p-trial p-2) by omega)
      dsimp only at k
      rw [Nat.add_mul] at k
      omega
    have k := (List.mem_cons.mp m).resolve_left (Ne.symm e)
    specialize ih k (valid_cons v)
    obtain ⟨d,i⟩ := ih w
    have j := (ih (capacity w [q])).2
    rw [←Forward.pack,List.nil_append,←Forward.pack,List.nil_append] at j
    rw [List.erase_cons_tail (by simp [e]),den,den,envelope,envelope,d]
    constructor
    · exact Nat.mul_left_comm .. 
    rw [Nat.mul_add,Nat.mul_add,Nat.mul_left_comm (2*p-trial p) (2*capacity _ _ _ - _),
      Nat.mul_left_comm (2*p-trial p) 2,Nat.mul_left_comm (2*p-trial p) (2*q-trial q-2)]
    exact Nat.add_le_add (Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul_left _ j))
      (Nat.mul_le_mul_left _ i)

theorem skip_order (hp : Leaf p) (a : atomsOnly X) (out : p ∉ X)
    (e : ∀ i, ¬p ∣ i → w i ≤ u i) :
    envelope trial w X [] ≤ envelope trial u X [] := by
  induction X generalizing w u with
  | nil => exact Nat.le_refl _
  | cons q X ih =>
    have hq := a q (by simp)
    have neq : p ≠ q := fun h => out (by simp [h])
    have go {w u : Nat → Nat} := ih (w := w) (u := u) (fun _ m => a _ (List.mem_cons_of_mem _ m)) (fun m => out (List.mem_cons_of_mem _ m))
    have j := go (w := capacity w [q]) (u := capacity u [q]) (fun i h =>
      Nat.add_le_add (e i h) (e _ (miss_mul hp hq neq h)))
    rw [←Forward.pack,List.nil_append,←Forward.pack,List.nil_append] at j
    rw [envelope,envelope,capacity,capacity]
    exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _
      (Nat.sub_le_sub_right (Nat.mul_le_mul_left _ (e q (fun d => neq (leaf_eq hp hq d)))) _))
      (Nat.mul_le_mul_left _ j)) (Nat.mul_le_mul_left _ (go e))

theorem erase_rate (hp : Leaf p) (m : p ∈ X) (v : valid trial X)
    (a : atomsOnly X) (out : p ∉ X.erase p) (e : ∀ i, ¬p ∣ i → w i ≤ u i)
    (h : 1000*envelope trial u X [] ≤ b*den trial X) :
    1000*envelope trial w (X.erase p) [] ≤ b*den trial (X.erase p) := by
  obtain ⟨d,z⟩ := erase_cost m v u
  have g := skip_order hp (fun _ k => a _ (List.mem_of_mem_erase k)) out e
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*p-trial p by have := v p m; omega)
  rw [Nat.mul_left_comm,Nat.mul_left_comm (2*p-trial p) b,←d]
  exact Nat.le_trans (Nat.mul_le_mul_left 1000 (Nat.le_trans (Nat.mul_le_mul_left _ g) z)) h

end NDCSGeneral.Q3.Eleven
