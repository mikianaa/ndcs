import NDCSGeneral.Q3.AfterPair

namespace NDCSGeneral.Q3.After
open Grid Twenty Pure DP Sieve Three

def Branch (r u v x : Vec) :=
  ∃ F G M, Allowed false F ∧ Allowed false G ∧ allocate F G 11 = u ∧
    allocate F G 77 = v ∧ allocate F G 13 = x ∧ AllNeed r F G M

theorem split13 (m : Nat) : [13] ++ strip 13 m = strip 11 (2+m) := by
  have h : strip 11 2 = [13] := by rw [strip_segment (by decide)]; decide +kernel
  rw [strip_add,h]

theorem legal13 {b : Vec} (small : b.a ≤ 120 ∧ b.b ≤ 120 ∧ b.c ≤ 120 ∧ b.d ≤ 120) (m : Nat) :
    Common (sched13 b) (strip 13 m) ∧
    ∀ e ∈ coords, legal (sched13 b e) (strip 11 (2+m)) := by
  have common : Common (sched13 b) (strip 13 m) := by
    intro e _ p h
    exact if_neg (Nat.ne_of_gt (strip_mem.mp h).1)
  refine ⟨common,?_⟩
  intro e he p hp
  rw [←split13,List.singleton_append] at hp
  rcases List.mem_cons.mp hp with rfl|l
  · simp only [coords,List.mem_cons,List.not_mem_nil,or_false] at he
    simp only [sched13,if_true]
    rcases he with rfl|rfl|rfl|rfl <;> omega
  rw [common e he _ l]
  have := valid_policy 13 m p l
  unfold tenths; omega

variable {r u l v w b x : Vec} {V X : List Vec} {s t : Ticket} {Z : Nat}

theorem exclude (h : test r u l w b V X s t Z) (hv : v ∈ V) (hx : x ∈ X) : ¬Branch r u v x := by
  rintro ⟨F,G,M,hf,hg,rfl,rfl,rfl,need⟩
  simp only [test,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨small,hh⟩,hX⟩,cs⟩,ct⟩ := h
  obtain ⟨ha,hb,hc,hd,amount⟩ := hh _ hv
  have low : below l (allocate F G 77) := by
    intro e he
    simp only [coords,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl|rfl <;> assumption
  obtain ⟨cm,valid⟩ := legal13 small (262131+M)
  have a := reduced (weighted hf hg (adaptive need)) (by omega) valid _ (split13 _) cm (Twenty.triple w)
  let Y := strip 13 (262131+M)
  have fee : early r (Twenty.triple w) F G (sched13 b) [13] [] + s.Z + t.Z ≤ Z := by
    apply Nat.le_trans _ (hX _ hx)
    simp only [early,subsets,Nat.add_zero]
    have eq : weightAt (Twenty.triple w) (sched13 b) [] = Twenty.triple w := by simp [weightAt,baseDen]
    rw [eq]
    exact Nat.add_le_add (Nat.add_le_add (menu13 (r := r) (u := allocate F G 11) (X := allocate F G 13) (w := w) b low) (Nat.le_refl _)) (Nat.le_refl _)
  have cut := Nat.mul_le_mul_left (den policy Y) (Nat.le_trans fee amount)
  have left := pair_price hf hg low cs M
  have right := pair_price (F := times13 F) (G := times13 G) (fun n => hf _) (fun n => hg _) low ct M
  have eq : later r (Twenty.triple w) F G (sched13 b) [13].reverse =
      fun p j n => paired r (allocate F G 11) (allocate F G 77) (ordinary w b) (doubleW w) F G p j n +
      paired r (allocate F G 11) (allocate F G 77) zeroW (doubleW w) (times13 F) (times13 G) p j n :=
    funext fun p => funext fun j => funext fun n => later13 r w b F G p j n
  rw [eq,thin_plus] at a
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_comm _ s.Z,Nat.mul_comm _ t.Z] at cut
  unfold Y at cut
  omega

end NDCSGeneral.Q3.After
