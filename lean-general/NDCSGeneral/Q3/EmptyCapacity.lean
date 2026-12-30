import NDCSGeneral.Q3.EmptyMarks

namespace NDCSGeneral.Q3.Twelve
open DP Sieve Three Cells Forward
set_option maxHeartbeats 3500000
variable {s : Family} {b r : Int} {p k h : Nat} {e : Bool} {S D F : Trials} {U : ListAt}

def goodSize (D S : Trials) (p k : Nat) :=
  enough S.length k - if p ∈ D then 0 else enough (freeN D S) k

theorem unrestricted (a : Tall U k) (hp : Leaf p) (ps : ∀ i ∈ S, Leaf i) :
    capacity (indicator U) S p ≤ enough S.length k := by
  apply high_rank _ _ _ _ (fun _ => bit_le _)
  intro L m l
  exact if_neg (a p L hp (fun q v => ps q (m.subset v)) l)

theorem limited (a : Tall U k) (m : Limits D U) (l : ∀ i ∈ D, Leaf i)
    (hp : Leaf p) (ps : ∀ i ∈ S, Leaf i) :
    capacity (indicator U) S p ≤ goodSize D S p k := by
  unfold goodSize
  split
  · simpa using unrestricted a hp ps
  next np =>
    apply Nat.le_sub_of_add_le
    apply trimmed _ _ _ _ _ (fun _ => bit_le _)
    · intro L sub size; exact if_neg (a p L hp (fun i v => ps i (sub.subset v)) size)
    intro L sub miss
    apply if_neg
    apply m
    intro i mi dv
    rcases leaf_fold (l i mi) (fun j v => ps j (sub.subset v)) dv with d|h
    · exact np (leaf_eq (l i mi) hp d ▸ mi)
    exact miss i h mi

theorem free_size (D S : Trials) (p : Nat) :
    goodSize D S p 0 = 2^S.length - if p ∈ D then 0 else 2^(freeN D S) := by
  simp only [goodSize,enough_zero]

theorem sizes (m : Marks s b r e k D) (hp : Leaf p) (ps : ∀ i ∈ S, Leaf i) :
    capacity (indicator (raised s b r 3)) S p ≤ goodSize D S p 0 ∧
    capacity (indicator (raised s b r (side e))) S p ≤ goodSize D S p 0 :=
  ⟨limited (by intro _ _ _ _ l; omega) m.odd m.leaves hp ps,
    limited (by intro _ _ _ _ l; omega) m.extra m.leaves hp ps⟩

theorem base_cap (s : Family) (b r : Int) (e : Bool) (S : Trials) (p : Nat) :
    capacity (baseRow s b r) S p = 2^S.length + capacity (indicator (lower s b r e)) S p +
      capacity (indicator (lower s b r (!e))) S p := by
  unfold baseRow
  rw [cap_add (fun n => 1+indicator (lower s b r false) n) (indicator (lower s b r true)),
    cap_add (fun _ => 1) (indicator (lower s b r false)),constant_cap,Nat.mul_one]
  cases e <;> simp only [Bool.not_true,Bool.not_false] <;> omega

theorem raised_cap (s : Family) (b r : Int) (e : Bool) (S : Trials) (p : Nat) :
    capacity (liftRow s b r) S p = 2^S.length + capacity (indicator (raised s b r 3)) S p +
      capacity (indicator (raised s b r (side e))) S p +
      capacity (indicator (raised s b r (side (!e)))) S p := by
  unfold liftRow
  rw [cap_add (fun n => 1+indicator (raised s b r 3) n+indicator (raised s b r 2) n)
    (indicator (raised s b r 6)),cap_add (fun n => 1+indicator (raised s b r 3) n) (indicator (raised s b r 2)),
    cap_add (fun _ => 1) (indicator (raised s b r 3)),constant_cap,Nat.mul_one]
  cases e <;> simp [side] <;> omega

def hinges (t a c : Nat) := 3*(2*a-t)+(2*(a+c)-t)

noncomputable def pivotCost (s : Family) (b r : Int) (p : Nat) (S : Trials) :=
  hinges (schedule p) (capacity (baseRow s b r) S p) (capacity (liftRow s b r) S p)

theorem twin_formula (D S : Trials) (p h : Nat) (big : Bool) :
    payCost D (.twin h big) p S = hinges (schedule p)
      (2^S.length+2*goodSize D S p h)
      (2^S.length + (if big then 4 else 2)*goodSize D S p 0) := by
  rw [free_size]
  by_cases a : p ∈ D <;> cases big <;>
    simp [payCost,normalCost,specialCost,rowCost,lowCount,addedCount,goodSize,hinges,a]

theorem twin_hinges {t x y a b c d : Nat} (l : 2*x ≤ a+b) (g : 2*y ≤ c+d) :
    hinges t x y + hinges t x y ≤ hinges t a c + hinges t b d := by
  unfold hinges
  have : (2*x-t)+(2*x-t) ≤ (2*a-t)+(2*b-t) := by omega
  have : (2*(x+y)-t)+(2*(x+y)-t) ≤ (2*(a+c)-t)+(2*(b+d)-t) := by omega
  omega

theorem twin_bound (m : Marks s b r e k D) (n : Marks s b r (!e) h F)
    (u : Tall (lower s b r e) k) (v : Tall (lower s b r (!e)) h)
    (hp : Leaf p) (ps : ∀ i ∈ S, Leaf i) :
    pivotCost s b r p S + pivotCost s b r p S ≤
    payCost D (.twin h true) p S + payCost F (.twin k false) p S := by
  rw [twin_formula,twin_formula,pivotCost,base_cap s b r e,raised_cap s b r e]
  apply twin_hinges
  · have y := limited v m.low m.leaves hp ps
    have z := n.low
    rw [Bool.not_not] at z
    have x := limited u z n.leaves hp ps
    omega
  obtain ⟨x,y⟩ := sizes m hp ps
  have z := (sizes n hp ps).2
  simp only [↓reduceIte,Bool.false_eq_true]
  omega

theorem solo_bound {j : Nat} (m : Marks s b r e k D)
    (u : Tall (lower s b r e) k) (v : Tall (lower s b r (!e)) j)
    (hp : Leaf p) (ps : ∀ i ∈ S, Leaf i) :
    pivotCost s b r p S ≤ payCost D (.solo k j) p S := by
  have x := unrestricted u hp ps
  have y := unrestricted v hp ps
  obtain ⟨a,d⟩ := sizes m hp ps
  rw [free_size] at a d
  have z := capacity_limit (w := indicator (raised s b r (side (!e)))) (fun _ => bit_le _) S p
  rw [pivotCost,base_cap s b r e,raised_cap s b r e]
  by_cases g : p ∈ D <;>
    simp [payCost,normalCost,specialCost,rowCost,lowCount,addedCount,hinges,g] at a d ⊢ <;> omega

theorem wide_bound (u : Tall (lower s b r e) 5) (v : Tall (lower s b r (!e)) 5)
    (hp : Leaf p) (ps : ∀ i ∈ S, Leaf i) :
    pivotCost s b r p S ≤ payCost [] .wide p S := by
  have x := unrestricted u hp ps
  have y := unrestricted v hp ps
  have z := capacity_limit (lift_limit s b r) S p
  rw [pivotCost,base_cap s b r e]
  simp [payCost,normalCost,rowCost,lowCount,addedCount,hinges]
  omega

end NDCSGeneral.Q3.Twelve
