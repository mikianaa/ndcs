import NDCSGeneral.Q3.AfterPrefix

namespace NDCSGeneral.Q3.After
open DP Sieve Three Grid Twenty Pure

abbrev Fees := Coord → Nat → Nat
abbrev coords := [Vec.a, Vec.b, Vec.c, Vec.d]

def LegalFees (f : Fees) :=
  ∀ e ∈ coords, (∀ a b c, 2*a ≤ b+c → 2*f e a ≤ f e b + f e c) ∧
    ∀ x y z t, 3*f e (x+y+z+t) ≤ f e (x+3*y) + f e (x+3*z) + f e (x+3*t)

def total4 (r u v X Y Z T : Vec) (f : Fees) :=
  vs ⟨3,3,3,3⟩ fun e =>
    Pure.bill (e r) (11-e u) (e v) (f e) (e X) (e Y) (e Z) (e T)

def fourMax (r u v X : Vec) (f : Fees) :=
  let a := fun Y : Vec => vs ⟨1,1,1,1⟩ fun e => f e (e X+3*e Y)
  let b := fun Y : Vec => vs ⟨1,1,1,1⟩ fun e => 3*(10-e u)*f e (e X+e Y)
  let c := fun Y : Vec => vs ⟨1,1,1,1⟩ fun e => 3*(e r-1)*f e (e X+e Y)
  let base := vs ⟨3,3,3,3⟩ fun e => ((e r-1)*(10-e u)-e v)*f e (e X)
  base + peak (fun Y => b Y + a Y) + peak (fun Y => c Y + a Y) + peak a

def below (l v : Vec) := ∀ e ∈ coords, e l ≤ e v

variable {f : Fees} {r u v l w X Y Z T : Vec}

theorem scale_add (f g : Coord → Nat) :
    vs ⟨1,1,1,1⟩ f + vs ⟨1,1,1,1⟩ g = vs ⟨1,1,1,1⟩ (fun e => f e + g e) :=
  (vs_add ..).symm

theorem scale_three (f : Coord → Nat) :
    vs ⟨3,3,3,3⟩ f = vs ⟨1,1,1,1⟩ (fun e => 3*f e) := by simp [vs]

theorem upper4 (ok : LegalFees f) (low : below l v)
    (hy : Y ∈ options false) (hz : Z ∈ options false) (ht : T ∈ options false) :
    total4 r u v X Y Z T f ≤ fourMax r u l X f := by
  unfold fourMax
  dsimp only
  refine Nat.le_trans ?_ (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Nat.le_refl _) (peak_le _ hy)) (peak_le _ hz)) (peak_le _ ht))
  unfold total4
  simp only [scale_three,scale_add]
  apply vs_mono
  intro e m
  have h := (ok e m).2 (e X) (e Y) (e Z) (e T)
  have b := Nat.mul_le_mul_right (f e (e X)) (Nat.sub_le_sub_left (low e m) ((e r-1)*(10-e u)))
  simp only [Pure.bill,Pure.pool,show 11-e u-1=10-e u by omega,Nat.mul_assoc]
  omega

theorem middle4 (ok : LegalFees f) (A B C D : Vec) :
    2*total4 r u v (mid X A) (mid Y B) (mid Z C) (mid T D) f ≤
      total4 r u v X Y Z T f + total4 r u v A B C D f := by
  unfold total4
  rw [←vs_mul,←vs_add]
  apply vs_mono
  intro e m
  simp only [mid_coord e m]
  have half := (ok e m).1
  generalize e X = x, e Y = y, e Z = z, e T = t, e A = i, e B = j, e C = k, e D = l
  have h := Nat.mul_le_mul_left ((e r-1)*(11-e u-1)-e v) (half (avg x i) x i (by unfold avg; omega))
  have a := Nat.mul_le_mul_left (11-e u-1)
    (half (avg x i+avg y j) (x+y) (i+j) (by unfold avg; omega))
  have b := Nat.mul_le_mul_left (e r-1)
    (half (avg x i+avg z k) (x+z) (i+k) (by unfold avg; omega))
  have d := half (avg x i+avg y j+avg z k+avg t l) (x+y+z+t) (i+j+k+l) (by unfold avg; omega)
  simp only [Pure.bill,Pure.pool,Nat.mul_add,Nat.mul_left_comm _ 2] at h a b ⊢
  omega

theorem hinge_ok (w a b : Coord → Nat) :
    LegalFees (fun e x => w e * (a e * x - b e)) := by
  intro e _
  constructor
  · intro x y z h
    rw [Nat.mul_left_comm,←Nat.mul_add]
    apply Nat.mul_le_mul_left
    have m := Nat.mul_le_mul_left (a e) h
    rw [Nat.mul_add,Nat.mul_left_comm] at m
    omega
  intro x y z t
  rw [Nat.mul_left_comm,←Nat.mul_add,←Nat.mul_add]
  apply Nat.mul_le_mul_left
  simp only [Nat.mul_add,Nat.mul_left_comm _ 3]
  omega

theorem plus_ok {g : Fees} (h : LegalFees f) (j : LegalFees g) :
    LegalFees (fun e x => f e x + g e x) := by
  intro e m
  constructor
  · intro a b c l
    have := (h e m).1 a b c l; have := (j e m).1 a b c l; dsimp only; omega
  intro x y z t
  have := (h e m).2 x y z t; have := (j e m).2 x y z t; dsimp only; omega

theorem peak_upper {p : Vec → Nat} {b : Nat} (h : ∀ x ∈ options false, p x ≤ b) : peak p ≤ b := by
  suffices ∀ L : List Vec, (∀ x ∈ L, p x ≤ b) → ∀ a ≤ b, (L.map p).foldl max a ≤ b from
    this _ h 0 (Nat.zero_le _)
  intro L
  induction L with
  | nil => exact fun _ _ k => k
  | cons x L ih =>
    intro m a le
    exact ih (fun z l => m z (List.mem_cons_of_mem _ l)) _ (Nat.max_le.mpr ⟨le,m x (by simp)⟩)

def sched13 (b : Vec) (e : Coord) (p : Nat) := if p = 13 then e b else tenths policy p
def fee13 (w b : Vec) : Fees := fun e x => e w * (10*x-e b)

theorem menu13 (b : Vec) (low : below l v) :
    menu r u v (triple w) (sched13 b) 13 [] [] X ≤ fourMax r u l X (fee13 w b) := by
  simp only [menu,if_true]
  apply peak_upper; intro y hy
  apply peak_upper; intro z hz
  apply peak_upper; intro t ht
  have ok : LegalFees (fee13 w b) := hinge_ok (fun e => e w) (fun _ => 10) (fun e => e b)
  apply Nat.le_trans _ (upper4 (r := r) (u := u) (X := X) ok low hy hz ht)
  apply Nat.le_of_eq
  simp only [jointEntry,entry,List.length_nil,Nat.pow_zero,Nat.one_mul,skipLaw,
    Nat.add_zero,Nat.mul_one,sched13,if_true,total4,fee13,vs,Twenty.triple,Grid.hinge,Pure.bill,Pure.pool]
  simp only [Nat.mul_add]; ac_rfl

end NDCSGeneral.Q3.After
