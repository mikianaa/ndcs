import NDCSGeneral.Q3.RoleJoin

namespace NDCSGeneral.Q3.Thirteen
open DP Sieve Three Cells Forward Twelve
set_option maxHeartbeats 3000000

variable {k : Scheme} {j u v d y p : Nat} {f g : Nat → Nat} {S T P : Trials}

theorem less_need {a b : Nat} (h : a ≤ b) (j : Nat) : enough j b ≤ enough j a := by
  induction j generalizing a b with
  | zero => simp only [enough]; split <;> split <;> omega
  | succ j ih =>
    rw [enough,enough]
    exact Nat.add_le_add (ih h) (ih (Nat.sub_le_sub_right h 1))

theorem count_mono (h : u ≤ v) : countAt k j d u ≤ countAt k j d v := by
  unfold countAt
  repeat' split
  all_goals first | apply less_need; omega | omega

theorem tally_mono (h : u ≤ v) : tally k j S d u ≤ tally k j S d v := by
  induction S generalizing d u v with
  | nil => exact count_mono h
  | cons a S ih => exact Nat.add_le_add (ih h) (ih (Nat.add_le_add_right h _))

theorem tally_perm (h : S.Perm T) : tally k j S d u = tally k j T d u := by
  induction h generalizing d u with
  | nil => rfl
  | cons a h ih => rw [tally,tally,ih,ih]
  | swap a b S =>
    simp only [tally,show u+b+a=u+a+b by omega]
    omega
  | trans _ _ ih t => exact (ih ..).trans (t ..)

theorem amount_perm (h : S.Perm T) : amount k p j y S = amount k p j y T := by
  rw [amount,amount,h.length_eq,tally_perm h]

theorem amount_move (h : u ≤ v) : amount k p j y (u::S) ≤ amount k p j y (v::S) := by
  simp only [amount,List.length_cons,tally,Nat.zero_add]
  have := tally_mono (k := k) (j := j) (S := S) (d := 1) (Nat.add_le_add_left h y)
  omega

theorem tally_lim (k : Scheme) (j d u : Nat) (S : Trials) :
    tally k j S d u ≤ 2^(j+S.length) := by
  induction S generalizing u d with
  | nil =>
    simp only [tally,List.length_nil,Nat.add_zero,countAt]
    split <;> first | exact enough_max .. | (split <;> first | exact enough_max .. |
      (split <;> first | exact enough_max .. | exact Nat.zero_le _))
  | cons a S ih =>
    rw [tally,List.length_cons,←Nat.add_assoc,Nat.pow_succ,Nat.mul_two]
    exact Nat.add_le_add (ih ..) (ih ..)

theorem amount_lim (k : Scheme) (t j y : Nat) (L : Trials) :
    amount k t j y L ≤ 2*4*2^(j+L.length) := by
  have := tally_lim k j 0 y L
  unfold amount; omega

theorem zero_tally (j : Nat) (S : Trials) (d u : Nat) :
    tally k 0 (S ++ List.replicate j 0) d u = tally k j S d u := by
  induction S generalizing d u with
  | nil =>
    rw [List.nil_append,tally]
    induction j generalizing d with
    | zero => rfl
    | succ j ih =>
      rw [List.replicate_succ,tally,Nat.add_zero u,ih,ih]
      unfold countAt
      split <;> first | (rw [enough,show 1-(d+1)=1-d-1 by omega]) |
        (split <;> first | (rw [enough,show 2-(d+1)=2-d-1 by omega]) |
          (split <;> first | (rw [enough,show 3-(d+1)=3-d-1 by omega]) | rfl))
  | cons a L ih => rw [List.cons_append,tally,tally,ih,ih]

theorem zero_amount (j : Nat) (S : Trials) :
    amount k p 0 y (List.replicate j 0 ++ S) = amount k p j y S := by
  rw [amount_perm List.perm_append_comm,amount,amount,zero_tally,
    List.length_append,List.length_replicate,Nat.zero_add,Nat.add_comm S.length]

def pass (k : Scheme) (t y : Nat) (f : Nat → Nat) (S : Trials) :=
  amount k t 0 y (S.map f)

theorem pass_perm (k : Scheme) (t y : Nat) (f : Nat → Nat) (S T : Trials) (e : S.Perm T) :
    pass k t y f S = pass k t y f T := amount_perm (e.map f)

theorem better {a b : Nat} (nd : P.Nodup) (ha : a ∈ P) (hb : b ∈ P)
    (le : 2*a-schedule a ≤ 2*b-schedule b) (lo : f a ≤ f b)
    (e : g a = f b) (r : g b = f a) (same : ∀ i, i ≠ a → i ≠ b → f i = g i)
    (k : Scheme) (t y : Nat) :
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

end NDCSGeneral.Q3.Thirteen
