import NDCSGeneral.Q3.RankGlue

namespace NDCSGeneral.Q3.Twelve
open DP Sieve Three Cells
set_option maxRecDepth 35000
set_option maxHeartbeats 12000000

variable {P B D X : Trials} {a b p : Nat} {w : State} {k : Model}

theorem cost_mono {i l j t : Nat} (h : i ≤ l) :
    rowCost k t j l false ≤ rowCost k t j i false := by
  have := Nat.pow_le_pow_right (by decide : 0<2) h
  cases k with
  | twin r m =>
    have := enough_mono h r
    cases m <;> simp only [rowCost,lowCount,addedCount,Bool.false_eq_true,↓reduceIte] <;> omega
  | solo => simp only [rowCost,lowCount,addedCount,Bool.false_eq_true,↓reduceIte]; omega
  | wide => exact Nat.le_refl _

theorem cost_cap (k : Model) (t j i : Nat) (m : Bool) :
    rowCost k t j i m ≤ 2*17*2^j := by
  cases k with
  | twin r b =>
    have := enough_max j r
    cases b <;> simp only [rowCost,lowCount,addedCount] <;> omega
  | solo r s =>
    have := enough_max j r
    have := enough_max j s
    simp only [rowCost,lowCount,addedCount]; omega
  | wide =>
    have := enough_max j 5
    simp only [rowCost,lowCount,addedCount]; omega

theorem normal_perm (D : List Nat) (k : Model) (p : Nat) (S E : List Nat) (h : S.Perm E) :
    normalCost D k p S = normalCost D k p E := by rw [normalCost,normalCost,h.length_eq,free_perm D h]

theorem move_cost (nd : P.Nodup) (ha : a ∈ P) (hb : b ∈ P) (x : a ∉ D) (y : b ∈ D)
    (le : 2*a-schedule a ≤ 2*b-schedule b) (k : Model) (p : Nat) :
    mass schedule P (normalCost D k p) ≤ mass schedule P (normalCost (replaceAll D a b) k p) := by
  have ne : a ≠ b := by rintro rfl; contradiction
  apply swap_groups nd ha hb ne le (normal_perm D k p) (normal_perm _ k p)
  intro S na nb
  have e := free_replace y na nb
  have ma : a ∈ replaceAll D a b := (replaced y _).mpr (.inl rfl)
  have mb : b ∉ replaceAll D a b := by rw [replaced y]; simp [Ne.symm ne]
  simp only [normalCost,free_cons,List.length_cons,if_pos y,if_neg x,if_pos ma,if_neg mb,e,
    true_and]
  exact cost_mono (Nat.le_succ _)

theorem shift_inside (nd : P.Nodup) (nb : B.Nodup) (sub : B ⊆ P) (ord : Best B P)
    (h : D ⊆ P) (le : D.length ≤ B.length) (k : Model) (p : Nat) :
    mass schedule P (normalCost D k p) ≤ mass schedule P (normalCost B k p) := by
  generalize eq : freeN D B = n
  induction n using Nat.strongRecOn generalizing D with
  | ind n ih =>
    by_cases c : D ⊆ B
    · exact mono fun S _ => cost_mono (free_anti c S)
    obtain ⟨b,m,bx⟩ : ∃ b ∈ D, b ∉ B := by
      apply Classical.byContradiction
      intro no; exact c (fun r u => Classical.byContradiction (fun v => no ⟨r,u,v⟩))
    obtain ⟨a,u,ax⟩ : ∃ a ∈ B, a ∉ D := by
      apply Classical.byContradiction
      intro no
      have t : b::B ⊆ D := List.cons_subset.mpr ⟨m,fun r e =>
        Classical.byContradiction (fun v => no ⟨r,e,v⟩)⟩
      have := slot_length (List.nodup_cons.mpr ⟨bx,nb⟩) t
      simp at this; omega
    apply Nat.le_trans (move_cost nd (sub u) (h m) ax m (ord a u b (h m) bx) k p)
    have dec : freeN (replaceAll D a b) B < n := by
      have g := List.perm_cons_erase u
      have v : b ∉ B.erase a := fun e => bx (List.mem_of_mem_erase e)
      have ma : a ∈ replaceAll D a b := (replaced m _).mpr (.inl rfl)
      rw [←eq,free_perm D g,free_perm (replaceAll D a b) g,free_cons,free_cons,if_neg ax,if_pos ma,
        free_replace m nb.not_mem_erase v]
      omega
    apply ih _ dec _ _ rfl
    · intro i mi
      rcases (replaced m _).mp mi with rfl|z
      · exact sub u
      exact h z.1
    simpa [replaceAll] using le

theorem shift (nd : P.Nodup) (nb : B.Nodup) (sub : B ⊆ P) (ord : Best B P)
    (le : D.length ≤ B.length) (k : Model) (p : Nat) :
    mass schedule P (normalCost D k p) ≤ mass schedule P (normalCost B k p) := by
  let E := D.filter (fun i => decide (i ∈ P))
  have h : E ⊆ P := fun i m => of_decide_eq_true (List.mem_filter.mp m).2
  apply Nat.le_trans _ (shift_inside nd nb sub ord h (Nat.le_trans (List.length_filter_le ..) le) k p)
  apply mono
  intro S hs
  have e : freeN D S = freeN E S := by
    apply free_eq; intro i m; simp [E,hs.subset m]
  rw [normalCost,normalCost,e]
  exact Nat.le_refl _

theorem free_cost (nd : (P++B).Nodup) (k : Model) (p : Nat) :
    mass schedule (P++B) (normalCost B k p) =
      mass schedule P (fun S => blendedCost B k (schedule p) S.length false) := by
  rw [tensor]
  apply agree
  intro S hs
  unfold blendedCost
  apply agree
  intro T ht
  have dis : ∀ r ∈ S, r ∉ B := fun r m t => (List.nodup_append.mp nd).2.2 r (hs.subset m) r t rfl
  rw [normalCost,List.length_append,free_join dis ht.subset]
  rfl

theorem marked_cost (P B : List Nat) (k : Model) (p : Nat) :
    mass schedule (P++B) (specialCost k p) =
      mass schedule P (fun S => blendedCost B k (schedule p) S.length true) := by
  rw [tensor]
  apply agree
  intro S _
  unfold blendedCost
  apply agree
  intro T _
  rw [specialCost,List.length_append]; rfl

theorem mix_cap (v : valid schedule B) (k : Model) (p j : Nat) (m : Bool) :
    blendedCost B k (schedule p) j m ≤ 2*(den schedule B*(17*2^B.length))*2^j := by
  have n := normal v (2*17*2^(j+B.length))
  apply Nat.le_trans (m := mass schedule B (fun _ => 2*17*2^(j+B.length)))
  · apply mono
    intro S hs
    exact Nat.le_trans (cost_cap ..) (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left hs.length_le _)))
  rw [n,Nat.pow_add]; exact Nat.le_of_eq (by ac_rfl)

theorem cost_unit (nd : (P++B).Nodup) (v : valid schedule B)
    (ord : Best B (P++B)) (size : D.length ≤ B.length) (hp : Usable p)
    (st : Bounds schedule P weight lastBin w) (k : Model) :
    weight*mass schedule (P++B) (payCost D k p) ≤
      den schedule (P++B)*(2*p-schedule p)*rankedUnit B k p w (decide (p ∈ D)) := by
  have e : mass schedule (P++B) (payCost D k p) ≤
      mass schedule P (fun S => blendedCost B k (schedule p) S.length (decide (p ∈ D))) := by
    unfold payCost
    split
    · next m =>
        rw [decide_eq_true m,marked_cost]; exact Nat.le_refl _
    next m =>
      rw [decide_eq_false m,←free_cost nd]
      exact shift nd (List.nodup_append.mp nd).2.1 (List.subset_append_right ..) ord size k p
  have hd : 0 < 2*p-schedule p := Nat.lt_of_lt_of_le (by decide) (floor12 hp)
  have f := fee_bound (c := den schedule B*(17*2^B.length)) st
    (fun j => blendedCost B k (schedule p) j (decide (p ∈ D))) (fun j _ => mix_cap v k p j _) hd
  apply Nat.le_trans (Nat.mul_le_mul_left _ e)
  apply Nat.le_trans f
  apply Nat.le_trans (Nat.mul_le_mul_left _ (ceiling _ _ (den_pos v)))
  rw [den_append]
  unfold rankedUnit
  exact Nat.le_of_eq (by ac_rfl)

theorem invoice_step (D B : List Nat) (k : Model) (p : Nat) (X : List Nat) (w : State) :
    rankedUnit B k p w (decide (p ∈ D)) + invoiceCost D B k X (step lastBin (2*p-schedule p) w) ≤
      invoiceCost D B k (p::X) w := by
  let a := rankedUnit B k p w false
  let b := rankedUnit B k p w true
  let v := scanCost B k X (step lastBin (2*p-schedule p) w)
  have e := Nat.mul_le_mul_left (spots D X) (Nat.le_max_right (b-a) v.2)
  have z : b-a ≤ max (b-a) v.2 := Nat.le_max_left .. 
  have h : spots D (p::X) = spots D X + (if p ∈ D then 1 else 0) := by
    by_cases m : p ∈ D <;> simp [spots,m]
  change rankedUnit B k p w _ + (v.1 + spots D X*v.2) ≤ a+v.1+spots D (p::X)*max (b-a) v.2
  rw [h,Nat.add_mul]
  by_cases m : p ∈ D
  · rw [decide_eq_true m,if_pos m,Nat.one_mul]
    change b+_ ≤ _
    omega
  rw [decide_eq_false m,if_neg m,Nat.zero_mul]
  change a+_ ≤ _
  omega

theorem cost_prefix (nd : (P++B).Nodup) (v : valid schedule B) (ord : Best B (P++B))
    (size : D.length ≤ B.length) (nx : X.Nodup) (px : ∀ i ∈ X, Usable i)
    (ds : ∀ i ∈ X, i ∉ P++B) (best : Best B X)
    (st : Bounds schedule P weight lastBin w) (k : Model) :
    weight * mass schedule (P++B) (bill schedule (payCost D k) X) ≤
      den schedule (P++B) * den schedule X * invoiceCost D B k X w := by
  induction X generalizing P w with
  | nil =>
    have e : bill schedule (payCost D k) [] = fun _ => 0 := by funext; rfl
    rw [e,zero_mass,Nat.mul_zero]; exact Nat.zero_le _
  | cons p X ih =>
    have hp := px p (by simp)
    have hd : 2 ≤ 2*p-schedule p := Nat.le_trans (by decide) (floor12 hp)
    obtain ⟨np,nx⟩ := List.nodup_cons.mp nx
    have pre := cost_unit nd v ord size hp st k
    have dis := fun i m => ds i (List.mem_cons_of_mem p (l := X) m)
    have ord' : Best B ((p::P)++B) := by
      intro a ma b mb nb
      rcases List.mem_cons.mp mb with rfl|m
      · exact best a ma _ (by simp) nb
      exact ord a ma b m nb
    have recu := ih (P := p::P) (List.nodup_cons.mpr ⟨ds p (by simp),nd⟩) ord' nx
      (fun i m => px i (List.mem_cons_of_mem _ m))
      (fun i m u => dis i m ((List.mem_cons.mp u).resolve_left (by rintro rfl; contradiction)))
      (fun a h b m => best a h b (List.mem_cons_of_mem _ m)) (advance st hd)
    rw [List.cons_append,den] at recu
    rw [bill_step,den,Nat.mul_add,Nat.mul_left_comm weight]
    apply Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_left _ pre) recu)
    apply Nat.le_trans _ (Nat.mul_le_mul_left _ (invoice_step D B k p X w))
    rw [Nat.mul_add (den schedule (P++B) * ((2*p-schedule p)*den schedule X))]
    exact Nat.le_of_eq (by congr 1 <;> ac_rfl)


end NDCSGeneral.Q3.Twelve
