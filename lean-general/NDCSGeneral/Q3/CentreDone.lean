import NDCSGeneral.Q3.SevenLink

namespace NDCSGeneral.Q3.Thirteen
open DP Sieve Three Cells Forward Nine Ten Twelve
set_option maxHeartbeats 3000000
variable {s : Family} {b r : Int} {n : Nat}

theorem tag_limit (s : Family) (b r : Int) (n : Nat) :
    mass4 s b r n ≤ lists (Tagged s b r 1) (Tagged s b r 2) (Tagged s b r 3) n := by
  simp only [mass4,copies,count,lists,indicator,bit,List.filter_cons,decide_eq_true_eq]
  split <;> split <;> split <;> split <;> simp only [List.length_cons,List.filter_nil,List.length_nil] <;> grind

theorem reverse_lists {A B C : ListAt} (h : ∀ n, mass4 s b r n ≤ lists A B C n) (n : Nat) :
    mass4 s b r n ≤ lists B A C n := by
  have := h n; unfold lists at *; omega

theorem centre (s : Family) (cl : Clean s) (ns : NoSix s) (b : Int)
    (sel : Central s b) : ¬Covers s := by
  intro cov
  obtain ⟨_,r,g,nc,opt⟩ := sel
  have a : Meet (Tagged s b r 1) := fun _ _ x y => tagAC_inter cl ns (.inl x) (.inl y)
  have d : Meet (Tagged s b r 2) := fun _ _ x y => tagB_inter cl ns x y
  have h : Linked (Tagged s b r 1) (Tagged s b r 3) :=
    fun _ _ x y => tagAC_inter cl ns (.inl x) (.inr y)
  have k : Linked (Tagged s b r 2) (Tagged s b r 3) :=
    fun _ _ x y => tagB_inter cl ns x (tagC_sub y)
  have c : Meet (Tagged s b r 3) := fun _ _ x y => d _ _ (tagC_sub x) (tagC_sub y)
  have o (i) : Solid (Tagged s b r i) := fun _ y => y.1
  rcases opt with ⟨x,y⟩|⟨p,hp,l,⟨x,y⟩|⟨x,y,_⟩⟩
  · exact cheap_row cov g (tag_limit s b r) (intersecting (o 1) x a)
      (intersecting (o 2) y d) (intersecting (o 3) nc c)
  · exact single_row cov g (tag_limit s b r) hp l
      (fun _ m => hp.dvd_of_gcd (a _ _ x m)) y (intersecting (o 2) y d) nc
      (fun _ m => hp.dvd_of_gcd (h _ _ x m)) k
  exact single_row cov g (reverse_lists (tag_limit s b r)) hp l
    (fun _ m => hp.dvd_of_gcd (d _ _ y m)) x (intersecting (o 1) x a) nc
    (fun _ m => hp.dvd_of_gcd (k _ _ y m)) h

theorem at_five (s : Family) (cov : Covers s) (cl : Clean s) (ns : NoSix s)
    (b : Int) (hb : Parity s b) : AtFive s b :=
  Classical.byContradiction (fun no => centre s cl ns b
    (central cov cl ns no (focus cov cl ns hb no) hb) cov)

end NDCSGeneral.Q3.Thirteen
