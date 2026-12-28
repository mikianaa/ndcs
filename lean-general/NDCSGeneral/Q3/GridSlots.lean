import NDCSGeneral.Q3.GridCurve

namespace NDCSGeneral.Q3.Grid
open DP Sieve Three Tail

structure Vec where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  deriving DecidableEq

def targets (mixed : Bool) : List Vec :=
  if mixed then [⟨1,1,0,0⟩,⟨0,0,1,0⟩,⟨0,0,0,1⟩] else [⟨1,1,0,0⟩,⟨0,0,1,1⟩]
def spots : List Vec := [⟨1,0,0,0⟩,⟨0,1,0,0⟩,⟨0,0,1,0⟩,⟨0,0,0,1⟩]
def doubled (x y : Nat) := 1+2*(x+y)
def corner (x y : Vec) : Vec :=
  ⟨doubled x.a y.a,doubled x.b y.b,doubled x.c y.c,doubled x.d y.d⟩
def options (mixed : Bool) : List Vec :=
  (targets mixed).flatMap fun x => spots.map (corner x)
def avg (x y : Nat) := (x+y)/2
def remain (x y : Vec) : Vec :=
  ⟨7-avg x.a y.a,7-avg x.b y.b,7-avg x.c y.c,7-avg x.d y.d⟩

def total (r w : Vec) := w.a*r.a+w.b*r.b+w.c*r.c+w.d*r.d
def charge (r w : Nat) (f : Nat → Nat) (x y : Nat) :=
  w*(f (x+y)+(r-1)*f x)
def joint (r w X Y : Vec) (f : Nat → Nat) :=
  charge r.a w.a f X.a Y.a + charge r.b w.b f X.b Y.b +
  charge r.c w.c f X.c Y.c + charge r.d w.d f X.d Y.d

def within (X : Vec) := X.a ≤ 5 ∧ X.b ≤ 5 ∧ X.c ≤ 5 ∧ X.d ≤ 5
theorem option_bound {mixed : Bool} {X : Vec} (hx : X ∈ options mixed) : within X := by
  have e : ∀ m : Bool, ∀ x ∈ options m, x.a ≤ 5 ∧ x.b ≤ 5 ∧ x.c ≤ 5 ∧ x.d ≤ 5 := by decide +kernel
  exact e mixed X hx

def testKnots (mixed : Bool) (r w : Vec) (U : List Nat) (C : Curve) :=
  decide (U.length = 10) &&
  U.all (fun u => decide (u ≤ read U 0)) &&
  C.all (fun z => decide (z.1 ≤ 10)) &&
  (List.range 10).all fun l =>
    decide (curve C (knot l) = read U l) &&
    (options mixed).all fun X => (options mixed).all fun Y =>
      decide (joint r w X Y (knot l) ≤ read U l)

def Peaks (mixed : Bool) (r w : Vec) (U : List Nat) :=
  ∀ X ∈ options mixed, ∀ Y ∈ options mixed, ∀ l, joint r w X Y (knot l) ≤ read U l

variable {mixed : Bool} {r w X Y : Vec} {U : List Nat} {C : Curve}

theorem knots_sound (ok : testKnots mixed r w U C) :
    Shape U ∧ Fits C U ∧ Peaks mixed r w U := by
  simp only [testKnots,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,List.mem_range] at ok
  obtain ⟨⟨⟨l,u⟩,c⟩,h⟩ := ok
  refine ⟨⟨l,?_⟩,?_,?_⟩
  · intro k
    by_cases e : k < U.length
    · simpa [DP.read,e] using u _ (List.getElem_mem e)
    simp [DP.read,List.getElem?_eq_none (Nat.le_of_not_gt e)]
  · intro k
    by_cases e : k < 10
    · exact (h _ e).1
    rw [above l (Nat.le_of_not_gt e)]
    clear h
    induction C with
    | nil => rfl
    | cons z T ih =>
      obtain ⟨i,a⟩ := z
      have v : i ≤ 10 := c (i,a) (by simp)
      rw [curve,ih (fun z m => c _ (List.mem_cons_of_mem _ m)),knot,Nat.sub_eq_zero_of_le (by omega)]
      simp
  intro x hx y hy k
  by_cases e : k < 10
  · exact (h _ e).2 x hx y hy
  obtain ⟨a,b,c',d⟩ := option_bound hx
  obtain ⟨f,g,i,j⟩ := option_bound hy
  simp only [joint,charge,knot,Nat.sub_eq_zero_of_le (show x.a+y.a ≤ k by omega),
    Nat.sub_eq_zero_of_le (show x.b+y.b ≤ k by omega),Nat.sub_eq_zero_of_le (show x.c+y.c ≤ k by omega),
    Nat.sub_eq_zero_of_le (show x.d+y.d ≤ k by omega),Nat.sub_eq_zero_of_le (show x.a ≤ k by omega),
    Nat.sub_eq_zero_of_le (show x.b ≤ k by omega),Nat.sub_eq_zero_of_le (show x.c ≤ k by omega),
    Nat.sub_eq_zero_of_le (show x.d ≤ k by omega),Nat.mul_zero,Nat.add_zero,Nat.zero_le]

theorem charge_linear (l u x y : Nat) (f g : Nat → Nat) (a b : Nat) :
    charge l u (fun k => a*f k+b*g k) x y = a*charge l u f x y+b*charge l u g x y := by
  unfold charge; grind

theorem joint_linear (r w X Y : Vec) (f g : Nat → Nat) (a b : Nat) :
    joint r w X Y (fun k => a*f k+b*g k) = a*joint r w X Y f+b*joint r w X Y g := by
  simp only [joint,charge_linear,Nat.mul_add]; omega

theorem joint_bound (h : Peaks mixed r w U) (hx : X ∈ options mixed) (hy : Y ∈ options mixed)
    (p j : Nat) : joint r w X Y (scaleAt p j) ≤ tariff U p j := by
  let e := 2*2^j
  have he : 0 < e := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
  have eq : scaleAt p j = fun x => (e-plan p%e)*knot (plan p/e) x +
      plan p%e*knot (plan p/e+1) x := funext (interpolated e (plan p) he)
  rw [eq,joint_linear]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (h X hx Y hy _)) (Nat.mul_le_mul_left _ (h X hx Y hy _))

abbrev Choice := Nat → Vec
def Allowed (mixed : Bool) (F : Choice) := ∀ n, F n ∈ options mixed
def offer (r w : Vec) (F : Choice) (p j n : Nat) := joint r w (F n) (F (n*7)) (scaleAt p j)
def gap (r w : Vec) (U : List Nat) (F : Choice) (p j n : Nat) :=
  tariff U p j - offer r w F p j n

theorem paid_peak {F : Choice} (h : Peaks mixed r w U) (hf : Allowed mixed F) (X : Trials) :
    thin plan (offer r w F) X 0 1 + thin plan (gap r w U F) X 0 1 =
      thin plan (fun p j _ => tariff U p j) X 0 1 := by
  have e := thin_linear (τ := plan) (offer r w F) (gap r w U F) 1 1 X 0 1
  simp only [Nat.one_mul] at e
  rw [←e]
  congr 1
  funext p j n
  exact Nat.add_sub_of_le (joint_bound h (hf n) (hf (n*7)) p j)

end NDCSGeneral.Q3.Grid
