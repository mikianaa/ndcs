import NDCSGeneral.Q3.PinJoin
import NDCSGeneral.Q3.RoleLaw

namespace NDCSGeneral.Q3.Thirteen
open DP Sieve Three Cells
set_option maxHeartbeats 16000000
set_option maxRecDepth 48000

namespace Pin
open DP Sieve Three Cells Forward Twelve
set_option maxHeartbeats 3000000

variable {k : Kind} {j u v d y p : Nat} {f g : Nat → Nat} {S T P : Trials}

theorem amount_perm (h : S.Perm T) : amount k p j y S = amount k p j y T := by
  rw [amount,amount,h.length_eq,tally_perm h,tally_perm h]

theorem amount_move (h : u ≤ v) : amount k p j y (u::S) ≤ amount k p j y (v::S) := by
  simp only [amount,List.length_cons,tally,Nat.zero_add]
  have := tally_mono (k := k.left) (j := j) (S := S) (d := 1) (Nat.add_le_add_left h y)
  have := tally_mono (k := k.right) (j := j) (S := S) (d := 1) (Nat.add_le_add_left h y)
  omega

theorem amount_lim (k : Kind) (t j y : Nat) (L : Trials) :
    amount k t j y L ≤ 2*4*2^(j+L.length) := by
  have := tally_lim k.left j 0 y L
  have := tally_lim k.right j 0 y L
  unfold amount; omega

theorem zero_amount (j : Nat) (S : Trials) :
    amount k p 0 y (List.replicate j 0 ++ S) = amount k p j y S := by
  rw [amount_perm List.perm_append_comm,amount,amount,zero_tally,zero_tally,
    List.length_append,List.length_replicate,Nat.zero_add,Nat.add_comm S.length]

def pass (k : Kind) (t y : Nat) (f : Nat → Nat) (S : Trials) :=
  amount k t 0 y (S.map f)

theorem pass_perm (k : Kind) (t y : Nat) (f : Nat → Nat) (S T : Trials) (e : S.Perm T) :
    pass k t y f S = pass k t y f T := amount_perm (e.map f)

theorem better {a b : Nat} (nd : P.Nodup) (ha : a ∈ P) (hb : b ∈ P)
    (le : 2*a-schedule a ≤ 2*b-schedule b) (lo : f a ≤ f b)
    (e : g a = f b) (r : g b = f a) (same : ∀ i, i ≠ a → i ≠ b → f i = g i)
    (k : Kind) (t y : Nat) :
    mass schedule P (pass k t y f) ≤ mass schedule P (pass k t y g) := by
  by_cases eq : a=b
  · subst b
    have h : f=g := by funext i; by_cases m : i=a; exact m ▸ e.symm; exact same i m m
    rw [h]; exact Nat.le_refl _
  apply swap_groups nd ha hb eq le (pass_perm k t y f) (pass_perm k t y g)
  intro S na nb
  have u : S.map f = S.map g := List.map_congr_left (fun {i} m =>
    same _ (by rintro rfl; contradiction) (by rintro rfl; contradiction))
  simp only [pass,List.map_cons,u,e,r]
  exact ⟨trivial,amount_perm (.swap ..),trivial,trivial,amount_move lo⟩


end Pin

end NDCSGeneral.Q3.Thirteen
