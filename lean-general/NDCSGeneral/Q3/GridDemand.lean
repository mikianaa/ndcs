import NDCSGeneral.Q3.GridSlots

namespace NDCSGeneral.Q3.Grid
open DP Sieve Three Cells

variable {s : Family} {b r c : Int} {M : Nat}

theorem retained_cell (cov : Covers s) (cl : Clean s) (hb : Parity s b)
    (h : AtFive s b) (sur : Survives s b r c) (lim : Bound s M)
    {w : Nat → Nat} (cap : ∀ n, copies cellTags (CellUse s b r c) n ≤ w n)
    {a : Nat} (ha : 1 ≤ a) (hi : a ≤ 7)
    (loss : copies cellTags (CellUse s b r c) 7 + a ≤ 7) : rowDemand a w M := by
  intro n le τ hv
  let σ := fun p => if p=7 then 14-2*a else τ p
  have eq : ∀ p ∈ strip 7 n, σ p = τ p := fun p m =>
    if_neg (Nat.ne_of_gt (strip_mem.mp m).1)
  have vσ : valid σ (primes 7 (7+n)) := by
    rw [seven_grid]
    intro p m
    rcases List.mem_cons.mp m with rfl|m
    · simp [σ]; omega
    rw [eq p m]; exact hv p m
  have bounded : Bound s (7+n) := fun d hd => Nat.le_trans (lim d hd) le
  have z := cell_charge cov cl hb h bounded sur vσ
  have low : den σ (primes 7 (7+n)) ≤ envelope σ (copies cellTags (CellUse s b r c))
      (primes 7 (7+n)) [] := by
    apply Nat.le_trans z
    apply price_envelope σ _ (by simp) (primes_nodup _ _)
    · rintro ⟨j,d⟩ hi' hu
      have ho : Outside d := hu.1
      exact ⟨hu,ho.1.2.1,fun _ hp hd => .inr (row5_support (entries_mem.mp hi').2 ho hp hd)⟩
    simpa using (show ∀ p ∈ primes 7 (7+n), Atom p from fun _ m => (primes_mem.mp m).2.2)
  obtain ⟨d,u⟩ := envelope_order cap eq [7]
  have l := (envelope_order cap eq []).2
  rw [seven_grid,den,envelope,capacity,d,show σ 7 = 14-2*a by simp [σ],
    Nat.sub_eq_zero_of_le (by omega : 2*copies cellTags (CellUse s b r c) 7 ≤ 14-2*a),
    Nat.zero_mul,Nat.zero_add,show 2*7-(14-2*a) = 2*a by omega,
    show 2*a-2 = 2*(a-1) by omega] at low
  rw [Nat.mul_assoc,Nat.mul_assoc 2 (a-1),←Nat.mul_add] at low
  exact Nat.le_trans (Nat.le_of_mul_le_mul_left low (by decide))
    (Nat.add_le_add u (Nat.mul_le_mul_left _ l))

def midway (F G : Choice) (e : Vec → Nat) (n : Nat) := avg (e (F n)) (e (G n))
def Demand (R : Vec) (F G : Choice) (M : Nat) :=
  rowDemand R.a (midway F G Vec.a) M ∧ rowDemand R.b (midway F G Vec.b) M ∧
  rowDemand R.c (midway F G Vec.c) M ∧ rowDemand R.d (midway F G Vec.d) M

theorem convex (e t x y u : Nat) (h : 2*x ≤ y+u) :
    2*hinge e t x ≤ hinge e t y + hinge e t u := by
  have a := Nat.mul_le_mul_left e h
  rw [Nat.mul_left_comm,Nat.mul_add] at a
  unfold hinge; omega

theorem half_charge (a w : Nat) (F G : Choice) (e : Vec → Nat) (p j n : Nat) :
    2*(w*rowScore a plan (midway F G e) p j n) ≤
    charge a w (scaleAt p j) (e (F n)) (e (F (n*7))) +
    charge a w (scaleAt p j) (e (G n)) (e (G (n*7))) := by
  have small (d : Nat) : 2*midway F G e d ≤ e (F d)+e (G d) := Nat.mul_div_le .. 
  have l := convex (2*2^j) (plan p) _ _ _ (small n)
  have z : 2*bundle (midway F G e) n ≤ e (F n)+e (F (n*7))+(e (G n)+e (G (n*7))) := by
    have := small n; have := small (n*7); unfold bundle; omega
  have h := convex (2*2^j) (plan p) _ _ _ z
  have k := Nat.mul_le_mul_left w (Nat.add_le_add h (Nat.mul_le_mul_left (a-1) l))
  simp only [charge,rowScore,scaled,scaleAt,hinge,Nat.one_mul,Nat.mul_assoc] at k ⊢
  exact Nat.le_trans (Nat.le_of_eq (by grind)) (Nat.le_trans k (Nat.le_of_eq (by grind)))

def pairScore (R W : Vec) (F G : Choice) (p j n : Nat) :=
  W.a*rowScore R.a plan (midway F G Vec.a) p j n + W.b*rowScore R.b plan (midway F G Vec.b) p j n +
  W.c*rowScore R.c plan (midway F G Vec.c) p j n + W.d*rowScore R.d plan (midway F G Vec.d) p j n

theorem midway_offer (R W : Vec) (F G : Choice) (L : Trials) :
    2*thin plan (pairScore R W F G) L 0 1 ≤
      thin plan (offer R W F) L 0 1 + thin plan (offer R W G) L 0 1 := by
  have add := thin_linear (τ := plan) (offer R W F) (offer R W G) 1 1 L 0 1
  have double := thin_linear (τ := plan) (pairScore R W F G) (pairScore R W F G) 2 0 L 0 1
  simp only [Nat.one_mul,Nat.zero_mul,Nat.add_zero] at add double
  rw [←double,←add]
  apply thin_mono
  intro p j n
  have a := half_charge R.a W.a F G Vec.a p j n
  have b' := half_charge R.b W.b F G Vec.b p j n
  have c' := half_charge R.c W.c F G Vec.c p j n
  have d := half_charge R.d W.d F G Vec.d p j n
  simp only [pairScore,offer,joint]; omega

theorem demand_lower {R : Vec} {F G : Choice} (h : Demand R F G M) (W : Vec) (n : Nat)
    (le : M ≤ 7+n) :
    total R W*den plan (strip 7 n) ≤ thin plan (pairScore R W F G) (strip 7 n) 0 1 := by
  have v : valid plan (strip 7 n) := valid_plan _ _
  have a := Nat.mul_le_mul_left W.a (single_thin h.1 le v)
  have b' := Nat.mul_le_mul_left W.b (single_thin h.2.1 le v)
  have c' := Nat.mul_le_mul_left W.c (single_thin h.2.2.1 le v)
  have d := Nat.mul_le_mul_left W.d (single_thin h.2.2.2 le v)
  simp only [total,Nat.add_mul,Nat.mul_assoc]
  have plus (A B : Score) : thin plan (fun p j u => A p j u+B p j u) (strip 7 n) 0 1 =
      thin plan A (strip 7 n) 0 1 + thin plan B (strip 7 n) 0 1 := by
    simpa only [Nat.one_mul] using thin_linear (τ := plan) A B 1 1 (strip 7 n) 0 1
  unfold pairScore
  rw [plus,plus,thin_linear]
  have scale (z : Nat) (A : Score) :
      thin plan (fun p j u => z*A p j u) (strip 7 n) 0 1 = z*thin plan A (strip 7 n) 0 1 := by
    simpa only [Nat.zero_mul,Nat.add_zero] using thin_linear (τ := plan) A A z 0 (strip 7 n) 0 1
  rw [scale,scale]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add a b') c') d

end NDCSGeneral.Q3.Grid
