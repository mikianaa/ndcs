import NDCSGeneral.Q3.PureSkip

namespace NDCSGeneral.Q3.Grid
open DP Sieve Three
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

def LateRow (a : Nat) (f : Nat → Nat) (n : Nat) :=
  a*den plan (strip 7 n) ≤ thin plan (skip11 (rowScore a plan f)) (strip 7 n) 0 1

def Later (R : Vec) (F G : Choice) (n : Nat) :=
  LateRow R.a (midway F G Vec.a) n ∧ LateRow R.b (midway F G Vec.b) n ∧
  LateRow R.c (midway F G Vec.c) n ∧ LateRow R.d (midway F G Vec.d) n

def latePair (R W : Vec) (F G : Choice) (p j n : Nat) :=
  W.a*skip11 (rowScore R.a plan (midway F G Vec.a)) p j n + W.b*skip11 (rowScore R.b plan (midway F G Vec.b)) p j n +
  W.c*skip11 (rowScore R.c plan (midway F G Vec.c)) p j n + W.d*skip11 (rowScore R.d plan (midway F G Vec.d)) p j n

theorem later_offer (R W : Vec) (F G : Choice) (L : Trials) :
    2*thin plan (latePair R W F G) L 0 1 ≤
      thin plan (skip11 (offer R W F)) L 0 1 + thin plan (skip11 (offer R W G)) L 0 1 := by
  have add := thin_linear (τ := plan) (skip11 (offer R W F)) (skip11 (offer R W G)) 1 1 L 0 1
  have double := thin_linear (τ := plan) (latePair R W F G) (latePair R W F G) 2 0 L 0 1
  simp only [Nat.one_mul,Nat.zero_mul,Nat.add_zero] at add double
  rw [←double,←add]
  apply thin_mono
  intro p j n
  have a := half_charge R.a W.a F G Vec.a p j n
  have b' := half_charge R.b W.b F G Vec.b p j n
  have c' := half_charge R.c W.c F G Vec.c p j n
  have d := half_charge R.d W.d F G Vec.d p j n
  by_cases e : p = 11
  · simp [skip11,e,latePair]
  simp only [latePair,skip11,if_neg e,offer,joint]; omega

theorem later_lower {R : Vec} {F G : Choice} {n : Nat} (h : Later R F G n) (W : Vec) :
    total R W*den plan (strip 7 n) ≤ thin plan (latePair R W F G) (strip 7 n) 0 1 := by
  have a := Nat.mul_le_mul_left W.a h.1
  have b' := Nat.mul_le_mul_left W.b h.2.1
  have c' := Nat.mul_le_mul_left W.c h.2.2.1
  have d := Nat.mul_le_mul_left W.d h.2.2.2
  simp only [total,Nat.add_mul,Nat.mul_assoc]
  have plus (A B : Score) : thin plan (fun p j u => A p j u+B p j u) (strip 7 n) 0 1 =
      thin plan A (strip 7 n) 0 1 + thin plan B (strip 7 n) 0 1 := by
    simpa only [Nat.one_mul] using thin_linear (τ := plan) A B 1 1 (strip 7 n) 0 1
  unfold latePair
  rw [plus,plus,thin_linear]
  have scale (z : Nat) (A : Score) :
      thin plan (fun p j u => z*A p j u) (strip 7 n) 0 1 = z*thin plan A (strip 7 n) 0 1 := by
    simpa only [Nat.zero_mul,Nat.add_zero] using thin_linear (τ := plan) A A z 0 (strip 7 n) 0 1
  rw [scale,scale]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add a b') c') d


def LateBlank (r : Vec) :=
  ∀ F G M, Allowed false F → Allowed false G → Later r F G (262137+M) → False

theorem late_blank_price {r : Vec} (h : LateCheap r) : LateBlank r := by
  intro F G M hf hg d
  obtain ⟨w,g⟩ := h
  have l := later_lower d w
  have k := later_offer r w F G (strip 7 (262137+M))
  have u := g F hf M
  have v := g G hg M
  omega

theorem lperm2301 (r : Vec) (h : LateBlank (swap2301 r)) : LateBlank r := by
  have e : ∀ x ∈ options false, swap2301 x ∈ options false := by decide +kernel
  intro F G M f g d
  obtain ⟨a,b,c,z⟩ := d
  exact h (fun i => swap2301 (F i)) (fun i => swap2301 (G i)) M
    (fun i => e _ (f i)) (fun i => e _ (g i)) ⟨c,z,a,b⟩


theorem lperm0132 (r : Vec) (h : LateBlank (swap0132 r)) : LateBlank r := by
  have e : ∀ x ∈ options false, swap0132 x ∈ options false := by decide +kernel
  intro F G M f g d
  obtain ⟨a,b,c,z⟩ := d
  exact h (fun i => swap0132 (F i)) (fun i => swap0132 (G i)) M
    (fun i => e _ (f i)) (fun i => e _ (g i)) ⟨a,b,z,c⟩


theorem lperm3201 (r : Vec) (h : LateBlank (swap3201 r)) : LateBlank r := by
  have e : ∀ x ∈ options false, swap3201 x ∈ options false := by decide +kernel
  intro F G M f g d
  obtain ⟨a,b,c,z⟩ := d
  exact h (fun i => swap3201 (F i)) (fun i => swap3201 (G i)) M
    (fun i => e _ (f i)) (fun i => e _ (g i)) ⟨z,c,a,b⟩


theorem lperm1023 (r : Vec) (h : LateBlank (swap1023 r)) : LateBlank r := by
  have e : ∀ x ∈ options false, swap1023 x ∈ options false := by decide +kernel
  intro F G M f g d
  obtain ⟨a,b,c,z⟩ := d
  exact h (fun i => swap1023 (F i)) (fun i => swap1023 (G i)) M
    (fun i => e _ (f i)) (fun i => e _ (g i)) ⟨b,a,c,z⟩


theorem lperm2310 (r : Vec) (h : LateBlank (swap2310 r)) : LateBlank r := by
  have e : ∀ x ∈ options false, swap2310 x ∈ options false := by decide +kernel
  intro F G M f g d
  obtain ⟨a,b,c,z⟩ := d
  exact h (fun i => swap2310 (F i)) (fun i => swap2310 (G i)) M
    (fun i => e _ (f i)) (fun i => e _ (g i)) ⟨c,z,b,a⟩


theorem lperm1032 (r : Vec) (h : LateBlank (swap1032 r)) : LateBlank r := by
  have e : ∀ x ∈ options false, swap1032 x ∈ options false := by decide +kernel
  intro F G M f g d
  obtain ⟨a,b,c,z⟩ := d
  exact h (fun i => swap1032 (F i)) (fun i => swap1032 (G i)) M
    (fun i => e _ (f i)) (fun i => e _ (g i)) ⟨b,a,z,c⟩


theorem lperm3210 (r : Vec) (h : LateBlank (swap3210 r)) : LateBlank r := by
  have e : ∀ x ∈ options false, swap3210 x ∈ options false := by decide +kernel
  intro F G M f g d
  obtain ⟨a,b,c,z⟩ := d
  exact h (fun i => swap3210 (F i)) (fun i => swap3210 (G i)) M
    (fun i => e _ (f i)) (fun i => e _ (g i)) ⟨z,c,b,a⟩

end NDCSGeneral.Q3.Grid
