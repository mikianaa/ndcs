import NDCSGeneral.Q3.SingleCases

namespace NDCSGeneral.Q3.Ten
open DP Sieve Three Forward Nine
set_option maxHeartbeats 3000000
variable {s : Family} {b r : Int} {p q n : Nat}

theorem leaf_cap (h : LastRow s b r) (hp : Leaf p) :
    mass4 s b r p ≤ 2 ∧ (¬Slot s b r 6 p → mass4 s b r p ≤ 1) := by
  have a : ¬Tagged s b r 1 p := fun t => h.loc.no2p _ hp t.2.2.1.1 (t.2.2.1.2.1 (by decide))
  have c : ¬Tagged s b r 3 p := fun t => h.noB _ hp t.2.1
  have d (t : Tagged s b r 2 p) := t.2.resolve_left (h.noB _ hp)
  by_cases x : Tagged s b r 0 p <;> by_cases y : Tagged s b r 2 p <;>
    simp [mass4,copies,count,x,y,a,c] <;> exact d y

theorem cap_two (a : ¬Slot s b r 2 n) (u : ¬Slot s b r 3 n) :
    mass4 s b r n ≤ 2 := by
  have x : ¬Tagged s b r 1 n := fun t => a t.2.2.1
  have y : ¬Tagged s b r 3 n := fun t => u t.2.1
  by_cases v : Tagged s b r 0 n <;> by_cases w : Tagged s b r 2 n <;> simp [mass4,copies,count,v,w,x,y]

theorem cap_off (h : LastRow s b r) (hq : Leaf q) (u : Slot s b r 6 q)
    (i : Nat) (d : ¬q ∣ i) : mass4 s b r i ≤ 2 := by
  have x : ¬Tagged s b r 1 i := fun t => d (c_singleton h.loc.clean hq u t.1 (.inl t.2.2.1))
  have y : ¬Tagged s b r 3 i := fun t => d (c_singleton h.loc.clean hq u t.1 (.inr t.2.1))
  by_cases v : Tagged s b r 0 i <;> by_cases w : Tagged s b r 2 i <;> simp [mass4,copies,count,v,w,x,y]

theorem cap_five (h : LastRow s b r) (i : Nat) (d : ¬5 ∣ i) : mass4 s b r i ≤ 3 := by
  have x : ¬Tagged s b r 1 i := fun t => d (h.through _ t.1 t.2.2.1)
  by_cases v : Tagged s b r 0 i <;> by_cases w : Tagged s b r 2 i <;>
    by_cases y : Tagged s b r 3 i <;> simp [mass4,copies,count,v,w,x,y]

def pair35 (s : Family) (b r : Int) := Slot s b r 2 35 ∨ Slot s b r 3 35

theorem met (h : LastRow s b r) (hit : pair35 s b r) (u : Slot s b r 6 7)
    (i : Nat) (a : ¬5 ∣ i) (d : ¬7 ∣ i) : mass4 s b r i ≤ 1 := by
  have gc : Nat.gcd 35 i = 1 := by
    rw [show 35=5*7 by decide,Nat.gcd_mul_right_left_of_gcd_eq_one
      (Atom.coprime ⟨leaf5.ordinary.1,leaf5.2⟩ a)]
    exact Atom.coprime ⟨Cells.leaf_seven.ordinary.1,Cells.leaf_seven.2⟩ d
  have no (c : Slot s b r 6 i) : False := by
    have o : Ordinary 35 := by
      refine ⟨by decide,?_,by decide,by decide⟩
      intro k z
      have g := Nat.le_of_dvd (by decide : 0 < 35) z
      have kp : 0 < k := Nat.pos_of_dvd_of_pos (Nat.dvd_trans (Nat.dvd_mul_right ..) z) (by decide)
      have l : k < 6 := Nat.lt_of_not_ge fun l =>
        Nat.not_le_of_gt (by decide : 35 < 6*6) (Nat.le_trans (Nat.mul_le_mul l l) g)
      have : k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 := by omega
      rcases this with rfl|rfl|rfl|rfl|rfl <;> first | rfl | revert z; decide
    exact hit.elim (fun x => ac h.loc.clean o x c gc) (fun x => bc h.loc.clean o x c gc)
  have x : ¬Tagged s b r 1 i := fun t => a (h.through _ t.1 t.2.2.1)
  have y : ¬Tagged s b r 2 i := fun t =>
    d (c_singleton h.loc.clean Cells.leaf_seven u t.1 (.inr (t.2.resolve_right no)))
  have z : ¬Tagged s b r 3 i := fun t => y (tagC_sub t)
  by_cases v : Tagged s b r 0 i <;> simp [mass4,copies,count,v,x,y,z]

theorem only_seven (h : LastRow s b r) (eq : s.a 15%3 = s.a 30%3)
    (cov : Covers s) (u : Slot s b r 6 7)
    (none : ¬∃ q, Leaf q ∧ 11 ≤ q ∧ Slot s b r 6 q) : False := by
  have z : ¬Slot s b r 6 5 := fun t => h.diff (eq.trans (t.2.2 (by decide)))
  have y := (leaf_cap h leaf5).2 z
  have x := (leaf_cap h Cells.leaf_seven).1
  have off := cap_off h Cells.leaf_seven u
  apply marked_small cov h.good
  by_cases m : pair35 s b r
  · exact .inl ⟨by omega,x,four _ _ _ _,met h m u,by simp,off,cap_five h,four _ _ _⟩
  refine .inr ⟨by omega,x,cap_two (fun t => m (.inl t)) (fun t => m (.inr t)),
    fun i _ => off i,?_,off,cap_five h,four _ _ _⟩
  intro i mi _ _
  have k : strip 7 16 = [11,13,17,19,23] := by rw [strip_segment (by decide)]; decide +kernel
  rw [←k] at mi
  obtain ⟨_,_,e,m'⟩ := strip_mem.mp mi
  have hi : Leaf i := ⟨e,m'.2⟩
  have l : 11 ≤ i := by rw [k] at mi; simp at mi; omega
  exact Nat.lt_succ_of_le <| (leaf_cap h hi).2 (fun t => none ⟨i,hi,l,t⟩)

theorem singleton (s : Family) (b r : Int) (h : LastRow s b r)
    (eq : s.a 15%3 = s.a 30%3) (hc : HasC s b r) : ¬Covers s := by
  intro cov
  have z : ¬Slot s b r 6 5 := fun t => h.diff (eq.trans (t.2.2 (by decide)))
  by_cases large : ∃ q, Leaf q ∧ 11 ≤ q ∧ Slot s b r 6 q
  · obtain ⟨q,hq,l,u⟩ := large
    have off := cap_off h hq u
    have y := (leaf_cap h leaf5).2 z
    obtain ⟨x,j⟩ := leaf_cap h Cells.leaf_seven
    apply marked_large cov h.good hq l
    by_cases t : Slot s b r 6 7
    · refine .inr ⟨by omega,(leaf_cap h hq).1,four _ _ _ _,fun i _ => off i,?_,
        off,cap_off h Cells.leaf_seven t,four _ _ _⟩
      intro i m _ _; simp at m; subst i; exact Nat.lt_succ_of_le y
    refine .inl ⟨by omega,(leaf_cap h hq).1,four _ _ _ _,fun i _ => off i,?_,
      off,cap_five h,four _ _ _⟩
    intro i m _ _; simp at m; subst i; exact Nat.lt_succ_of_le (j t)
  obtain ⟨p,hp,u⟩ := hc
  have l : ¬11 ≤ p := fun a => large ⟨p,hp,a,u⟩
  rcases tiers hp with rfl|rfl|e|e
  · exact z u
  · exact only_seven h eq cov u large
  · omega
  omega

end NDCSGeneral.Q3.Ten
