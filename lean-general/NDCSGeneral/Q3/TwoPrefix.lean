import NDCSGeneral.Q3.TwoStep

namespace NDCSGeneral.Q3.Cells
open DP Sieve Three
variable {s : Family} {b r z : Int} {a c p : Nat} {P X : List Nat} {w : State}

def credit2 (a c : Nat) (X : List Nat) (v : Nat) := if a ∈ X ∨ c ∈ X then v else 0

theorem meter2_step (a c : Nat) (np : p ∉ X) (dis : ∀ i ∈ X, i ∉ P) (w : State) :
    let d := 2*p-schedule p
    let u := meter2 X (step lastBin d w)
    (fee lastBin 540 d (fixedFee p) w + if switched a c p P then fee lastBin 24 d (flexFee p) w else 0) +
      (u.1+credit2 a c X u.2) ≤ (meter2 (p::X) w).1 + credit2 a c (p::X) (meter2 (p::X) w).2 := by
  have excl : switched a c p P → ¬(a ∈ X ∨ c ∈ X) := by
    unfold switched; grind
  simp only [meter2,credit2,List.mem_cons]
  by_cases u : switched a c p P
  · have h : a=p ∨ a ∈ X ∨ c=p ∨ c ∈ X := by unfold switched at u; grind
    rw [if_pos u,if_neg (excl u),if_pos (by grind)]
    omega
  rw [if_neg u]
  split <;> split <;> first | omega | grind

theorem two_prefix (lay : Layout s b r z)
    (cl : Clean s) (ha : Point s b z a) (hc : Point s b z c) (ac : a ≠ c)
    (nd : P.Nodup) (pr : ∀ i ∈ P, Leaf i) (nx : X.Nodup) (px : ∀ i ∈ X, Usable i)
    (ds : ∀ i ∈ X, i ∉ P) (fst : 7 ∈ X → P=[] ∧ X.head?=some 7)
    (st : Bounds schedule P weight lastBin w) :
    48*weight * mass schedule P (bill schedule (bothRows s b r z) X) ≤
      den schedule P * den schedule X * ((meter2 X w).1 + credit2 a c X (meter2 X w).2) := by
  induction X generalizing P w with
  | nil =>
    have z : bill schedule (bothRows s b r z) [] = fun _ => 0 := by funext; rfl
    rw [z,zero_mass,Nat.mul_zero]; exact Nat.zero_le _
  | cons p X ih =>
    have hp := px p (by simp)
    have hd : 2 ≤ 2*p-schedule p := Nat.le_trans (by decide) (floor12 hp)
    obtain ⟨np,nx⟩ := List.nodup_cons.mp nx
    have pre := two_stage lay cl ha hc ac nd pr hp (fun eq => (fst (by simp [eq])).1) st
    have dis := fun i m => ds i (List.mem_cons_of_mem p (l := X) m)
    have recu := ih (P := p::P) (List.nodup_cons.mpr ⟨ds p (by simp),nd⟩)
      (by simp [hp.1]; exact pr)
      nx (fun i m => px i (List.mem_cons_of_mem _ m))
      (fun i m u => dis i m ((List.mem_cons.mp u).resolve_left (by rintro rfl; contradiction)))
      (by
        intro m
        have h := (fst (List.mem_cons_of_mem _ m)).2
        have e : p=7 := by simpa using h
        exact False.elim (np (e.symm ▸ m))) (advance st hd)
    rw [den] at recu
    rw [bill_step,den,Nat.mul_add,Nat.mul_left_comm (48*weight)]
    apply Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_left _ pre) recu)
    apply Nat.le_trans _ (Nat.mul_le_mul_left _ (meter2_step a c np dis w))
    rw [Nat.mul_add (den schedule P * ((2*p-schedule p)*den schedule X))]
    exact Nat.le_of_eq (by ac_rfl)

def twoPrice := 4737*10^33

theorem two_early (lay : Layout s b r z)
    (cl : Clean s) (ha : Point s b z a) (hc : Point s b z c) (ac : a ≠ c) :
    weight*bill schedule (bothRows s b r z) early [] ≤ den schedule early * twoPrice := by
  have pr : ∀ i ∈ early, Usable i := by
    intro i m
    have e := strip_mem.mp m
    have h : Leaf i := ⟨e.2.2.1,e.2.2.2.2⟩
    have := h.ordinary.2.2.1
    exact ⟨h,by omega⟩
  have fst : 7 ∈ early → ([] : List Nat)=[] ∧ early.head?=some 7 := by
    have eq : early = [7]++strip 7 4089 := by
      change strip 5 (2+4089) = _
      rw [strip_add,seven_list]
    rw [eq]; intros; exact ⟨rfl,rfl⟩
  have pre := two_prefix lay cl ha hc ac (P := []) (by simp) (by simp)
    (strip_nd 5 4091) pr (by simp) fst initial
  rw [den,Nat.one_mul,mass] at pre
  have calc2 : (meter2 early (start weight lastBin)).1 ≤ 48*(4695*10^33) ∧
      (meter2 early (start weight lastBin)).2 ≤ 48*(42*10^33) := by
    unfold early
    rw [strip_segment (by decide)]
    exact meter2_ok
  apply Nat.le_of_mul_le_mul_left _ (show 0<48 by decide)
  rw [←Nat.mul_assoc,Nat.mul_left_comm 48 (den schedule early)]
  apply Nat.le_trans pre
  apply Nat.mul_le_mul_left
  apply Nat.le_trans (Nat.add_le_add calc2.1 (Nat.le_trans _ calc2.2))
  · decide +kernel
  unfold credit2
  split
  · exact Nat.le_refl _
  exact Nat.zero_le _

end NDCSGeneral.Q3.Cells
