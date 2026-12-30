import NDCSGeneral.Q3.PackOff

namespace NDCSGeneral.Q3.Twelve
open DP Sieve Three Forward Nine Ten
variable {s : Family} {b r : Int}

def OffFive (s : Family) (b : Int) :=
  (∃ i, Tagged s b 0 1 i ∧ ¬5 ∣ i) ∧
  (s.mem 30 → s.a 30%2 ≠ b%2)

theorem off_five (cl : Clean s) (free : ¬BelowA s b 5) : OffFive s b := by
  constructor
  · apply Classical.byContradiction
    intro neg
    exact free fun i a => Classical.byContradiction fun d => neg ⟨i,a,d⟩
  intro h e
  exact free (forced_a (r := s.a 30) cl leaf5 ⟨h,fun _ => e,fun _ => rfl⟩)

theorem off_seven (cov : Covers s) (cl : Clean s) (ns : NoSix s)
    (no : ¬AtFive s b) (f : Focus s b) (hb : Parity s b)
    (a : NoOne (fun n => Tagged s b 0 1 n)) (g : Good s b r)
    (x : Tagged s b r 2 5) : ¬BelowA s b 7 := by
  intro u
  have nc : ¬Tagged s b r 3 5 := fun t => centre_free cov cl ns no f hb (forced_a cl leaf5 t.2.2.1)
  exact no_seven_five cov g u (fun t => a _ Cells.leaf_seven (tagA_row t)) (pinned cl ns leaf5 x) nc

def Central (s : Family) (b : Int) :=
  OffFive s b ∧ ∃ r, Good s b r ∧ NoOne (Tagged s b r 3) ∧
    ((NoOne (Tagged s b r 1) ∧ NoOne (Tagged s b r 2)) ∨
     ∃ p, Leaf p ∧ 7 ≤ p ∧
       ((Tagged s b r 1 p ∧ NoOne (Tagged s b r 2)) ∨
        (NoOne (Tagged s b r 1) ∧ Tagged s b r 2 p ∧ ∀ z, ¬Slot s b z 6 p)))

theorem central (cov : Covers s) (cl : Clean s) (ns : NoSix s)
    (no : ¬AtFive s b) (f : Focus s b) (hb : Parity s b) : Central s b := by
  refine ⟨off_five cl (centre_free cov cl ns no f hb),?_⟩
  by_cases a : NoOne (fun n => Tagged s b 0 1 n)
  · have na (z : Int) : NoOne (Tagged s b z 1) := fun p hp t => a p hp (tagA_row t)
    have give (z : Int) (p : Nat) (hp : Leaf p)
        (x : Tagged s b z 2 p) (nc : ∀ j, ¬Slot s b j 6 p) : NoOne (Tagged s b z 3) := by
      intro q hq y
      have e := (hq.2 _ (pinned cl ns hp x _ (tagC_sub y))).resolve_left
        (Nat.ne_of_gt hp.ordinary.1)
      subst q
      exact nc z y.2.2.1
    by_cases large : ∃ z, Good s b z ∧ ∃ p, Leaf p ∧ 11 ≤ p ∧ Tagged s b z 2 p
    · obtain ⟨z,g,p,hp,l,x⟩ := large
      have nc : ∀ j, ¬Slot s b j 6 p := fun _ => literal_six cov cl ns g hp l x
      exact ⟨z,g,give z p hp x nc,.inr ⟨p,hp,by omega,.inr ⟨na z,x,nc⟩⟩⟩
    by_cases emptyRow : ∃ z, Good s b z ∧ NoOne (Tagged s b z 2)
    · obtain ⟨z,g,d⟩ := emptyRow
      exact ⟨z,g,fun p hp x => d p hp (tagC_sub x),.inl ⟨na z,d⟩⟩
    have one (z : Int) (g : Good s b z) : Tagged s b z 2 5 ∨ Tagged s b z 2 7 := by
      apply Classical.byContradiction
      intro h
      apply emptyRow
      refine ⟨z,g,?_⟩
      intro p hp t
      rcases tiers hp with rfl|rfl|l|l
      · exact h (.inl t)
      · exact h (.inr t)
      · exact large ⟨z,g,p,hp,by omega,t⟩
      exact large ⟨z,g,p,hp,by omega,t⟩
    have hit (z j : Int) (g : Good s b z) (m : Good s b j)
        (y : Tagged s b z 2 5) (x : Tagged s b j 2 7) :
        ∃ r, Good s b r ∧ NoOne (Tagged s b r 3) ∧
          ((NoOne (Tagged s b r 1) ∧ NoOne (Tagged s b r 2)) ∨
            ∃ p, Leaf p ∧ 7 ≤ p ∧
            ((Tagged s b r 1 p ∧ NoOne (Tagged s b r 2)) ∨
             (NoOne (Tagged s b r 1) ∧ Tagged s b r 2 p ∧ ∀ k, ¬Slot s b k 6 p))) := by
      have nc : ∀ k, ¬Slot s b k 6 7 :=
        fun _ t => off_seven cov cl ns no f hb a g y (forced_a cl Cells.leaf_seven t)
      exact ⟨j,m,give j 7 Cells.leaf_seven x nc,
        .inr ⟨7,Cells.leaf_seven,by decide,.inr ⟨na j,x,nc⟩⟩⟩
    obtain ⟨z,g⟩ := good_exists s hb
    obtain ⟨j,r,ne⟩ := another_row s z
    have m := f.1 _ r
    rcases one z g with x|x <;> rcases one j m with y|y
    · exact (ne (f.2.1 _ _ g m _ leaf5 x y)).elim
    · exact hit z j g m x y
    · exact hit j z m g y x
    exact (ne (f.2.1 _ _ g m _ Cells.leaf_seven x y)).elim
  obtain ⟨z,g,d,k⟩ := f.2.2.2.resolve_left a
  have ex : ∃ p, Leaf p ∧ Tagged s b 0 1 p :=
    Classical.byContradiction (fun h => a (fun p hp x => h ⟨p,hp,x⟩))
  obtain ⟨p,hp,x⟩ := ex
  have l : p ≠ 5 := by rintro rfl; exact no (tagA_five.mp x)
  exact ⟨z,g,k,.inr ⟨p,hp,by have := tiers hp; omega,.inl ⟨tagA_row x,d⟩⟩⟩

end NDCSGeneral.Q3.Twelve
