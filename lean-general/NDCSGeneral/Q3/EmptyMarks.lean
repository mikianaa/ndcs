import NDCSGeneral.Q3.CostBound

namespace NDCSGeneral.Q3.Twelve
open DP Sieve Three Cells Forward
set_option maxHeartbeats 3000000
variable {s : Family} {b r : Int} {i n p k h : Nat} {e : Bool} {S D : Trials}

def lower (s : Family) (b r : Int) (e : Bool) (n : Nat) :=
  Outside n ∧ Slot s b r (if e then 6 else 3) n

def raised (s : Family) (b r : Int) (j n : Nat) :=
  Ordinary (n*5) ∧ Slot s b r j (n*5)

def side (e : Bool) := if e then 2 else 6

noncomputable def indicator (U : ListAt) (n : Nat) := bit (U n)

noncomputable def baseRow (s : Family) (b r : Int) (n : Nat) :=
  1 + indicator (lower s b r false) n + indicator (lower s b r true) n

noncomputable def liftRow (s : Family) (b r : Int) (n : Nat) :=
  1 + indicator (raised s b r 3) n + indicator (raised s b r 2) n + indicator (raised s b r 6) n

theorem off_bound (l : LastRow s b r) (d : ¬5 ∣ n) :
    mass4 s b r n ≤ baseRow s b r n := by
  have x : ¬Tagged s b r 1 n := fun t => d (l.through _ t.1 t.2.2.1)
  have a (v : Tagged s b r 2 n) : lower s b r false n ∨ lower s b r true n :=
    v.2.imp (fun y => ⟨⟨v.1,d⟩,y⟩) (fun y => ⟨⟨v.1,d⟩,y⟩)
  have c (v : Tagged s b r 3 n) : lower s b r false n ∧ lower s b r true n :=
    ⟨⟨⟨v.1,d⟩,v.2.1⟩,⟨⟨v.1,d⟩,v.2.2.1⟩⟩
  simp only [mass4,copies,count,baseRow,indicator,bit,List.filter_cons,decide_eq_true_eq]
  split <;> split <;> split <;> split <;> simp only [List.length_cons,List.filter_nil,List.length_nil] <;> grind

theorem raised_bound (s : Family) (b r : Int) (n : Nat) :
    mass4 s b r (n*5) ≤ liftRow s b r n := by
  have a (v : Tagged s b r 2 (n*5)) : raised s b r 3 n ∨ raised s b r 6 n :=
    v.2.imp (fun y => ⟨v.1,y⟩) (fun y => ⟨v.1,y⟩)
  have c (v : Tagged s b r 3 (n*5)) : raised s b r 3 n ∧ raised s b r 6 n :=
    ⟨⟨v.1,v.2.1⟩,⟨v.1,v.2.2.1⟩⟩
  have x (v : Tagged s b r 1 (n*5)) : raised s b r 2 n := ⟨v.1,v.2.2.1⟩
  simp only [mass4,copies,count,liftRow,indicator,bit,List.filter_cons,decide_eq_true_eq]
  split <;> split <;> split <;> split <;> simp only [List.length_cons,List.filter_nil,List.length_nil] <;> grind

theorem base_limit (s : Family) (b r : Int) (n : Nat) : baseRow s b r n ≤ 3 :=
  Nat.add_le_add (Nat.add_le_add_left (bit_le _) 1) (bit_le _)

theorem lift_limit (s : Family) (b r : Int) (n : Nat) : liftRow s b r n ≤ 4 :=
  Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left (bit_le _) 1) (bit_le _)) (bit_le _)

theorem cross_lower (cl : Clean s) (t : lower s b r e n) (u : lower s b r (!e) i) :
    Nat.gcd n i ≠ 1 := by
  cases e
  · exact bc cl t.1.1 t.2 u.2
  rw [Nat.gcd_comm]
  exact bc cl u.1.1 u.2 t.2

theorem cross_raised (cl : Clean s) (t : lower s b r e n)
    (u : raised s b r 3 i ∨ raised s b r (side e) i) : Nat.gcd n i ≠ 1 := by
  have x : Nat.gcd n (i*5) ≠ 1 := by
    cases e
    · exact u.elim (fun a => bb cl t.1.1 t.2 a.2) (fun a => bc cl t.1.1 t.2 a.2)
    rw [Nat.gcd_comm]
    exact u.elim (fun a => bc cl a.1 a.2 t.2) (fun a => ac cl a.1 a.2 t.2)
  have y : Nat.gcd n 5 = 1 := by
    rw [Nat.gcd_comm]; exact Atom.coprime ⟨leaf5.ordinary.1,leaf5.2⟩ t.1.2
  rw [Nat.mul_comm,Nat.gcd_mul_right_right_of_gcd_eq_one y] at x
  exact x

def Tall (U : ListAt) (k : Nat) :=
  ∀ p L, Leaf p → (∀ q ∈ L, Leaf q) → List.length L < k → ¬U (L.foldl Nat.mul p)

def Limits (D : Trials) (U : ListAt) := ∀ n, Cells.Avoid D n → ¬U n

structure Marks (s : Family) (b r : Int) (e : Bool) (k : Nat) (D : Trials) : Prop where
  size : D.length ≤ k+1
  leaves : ∀ i ∈ D, Leaf i
  low : Limits D (lower s b r (!e))
  odd : Limits D (raised s b r 3)
  extra : Limits D (raised s b r (side e))

theorem marks (cl : Clean s) (short : ¬Tall (lower s b r e) (k+1)) :
    ∃ D, Marks s b r e k D := by
  obtain ⟨p,L,hp,l,len,x⟩ : ∃ p L, Leaf p ∧ (∀ q ∈ L, Leaf q) ∧
      List.length L < k+1 ∧ lower s b r e (L.foldl Nat.mul p) := by
    apply Classical.byContradiction
    exact fun no => short (fun p L hp m z u => no ⟨p,L,hp,m,z,u⟩)
  have g (i : Nat) (a : Cells.Avoid (p::L) i) : ¬Nat.gcd (L.foldl Nat.mul p) i ≠ 1 := by
    intro d
    obtain ⟨q,hq,dq,d'⟩ := (support_meet x.1.1).mp d
    apply a q _ d'
    rcases leaf_fold hq l dq with u|m
    · exact List.mem_cons.mpr (.inl (leaf_eq hq hp u))
    exact List.mem_cons_of_mem _ m
  exact ⟨p::L,by simp; omega,by simp [hp]; exact l,
    fun i a u => g i a (cross_lower cl x u),fun i a u => g i a (cross_raised cl x (.inl u)),
    fun i a u => g i a (cross_raised cl x (.inr u))⟩

structure Grade (s : Family) (b r : Int) (e : Bool) (k : Nat) : Prop where
  min : 1 ≤ k
  max : k ≤ 5
  tall : Tall (lower s b r e) k
  short : k < 5 → ∃ D, Marks s b r e k D

theorem classify_low (l : LastRow s b r) (none : ¬HasC s b r) (e : Bool) :
    ∃ k, Grade s b r e k := by
  have a : Tall (lower s b r e) 1 := by
    intro p L hp _ size x
    have : L = [] := List.length_eq_zero_iff.mp (by omega)
    subst L
    cases e
    · exact l.noB p hp x.2
    exact none ⟨p,hp,x.2⟩
  have go (j i : Nat) (lo : 1 ≤ i) (eq : i+j=5) (h : Tall (lower s b r e) i) :
      ∃ k, Grade s b r e k := by
    induction j generalizing i with
    | zero => exact ⟨i,lo,by omega,h,by intro; omega⟩
    | succ j ih =>
      by_cases u : Tall (lower s b r e) (i+1)
      · exact ih (i+1) (by omega) (by omega) u
      exact ⟨i,lo,by omega,h,fun _ => marks l.loc.clean u⟩
  exact go 4 1 (by decide) rfl a

end NDCSGeneral.Q3.Twelve
