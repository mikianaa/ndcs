import NDCSGeneral.Q3.LawBudget

namespace NDCSGeneral.Q3.Eleven
open DP Sieve Three Grid Twenty Pure Tail After Next
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

def immediate (r u v w : Vec) (τ : Schedules) (p : Nat) (T R : Trials) :=
  charge r u v fun e => fee w τ T R (Grid.hinge 10 (τ e p)) e

theorem immediate_eq (r u v w : Vec) (τ : Schedules) (p : Nat) (T R : Trials) (X Y Z S : Vec) :
    immediate r u v w τ p T R X Y Z S = jointEntry r u v w τ p T R X Y Z S := by
  simp only [immediate,charge,fee,at4_eq,snap_eq,jointEntry,entry,vs,Pure.bill,Pure.pool,
    skip_add,skip_mul,Nat.mul_add,Grid.hinge,Nat.mul_assoc 10]
  ac_rfl

def holds (a : Option Vec) (x : Vec) := match a with
  | none => x ∈ incidences
  | some y => x = y

def quoteEarly (r u v w : Vec) (τ : Schedules) (p : Nat) (a : Option Vec) (T R : Trials) :=
  let F := fun X => peak fun Y => peak fun Z => peak fun S =>
    immediate r u v w τ p T R X Y Z S
  match a with
  | some x => if T = [] then F x else peak F
  | none => peak F

theorem wild {a : Option Vec} {x : Vec} (h : holds a x)
    (r u v w : Vec) (τ : Schedules) (p : Nat) (T R : Trials) :
    menu r u v w τ p T R x ≤ quoteEarly r u v w τ p a T R := by
  cases a with
  | some y =>
    change x = y at h; subst y
    simp only [quoteEarly,immediate_eq,menu,Nat.le_refl]
  | none =>
    obtain ⟨A,m,D,n,rfl⟩ := realize _ h
    simp only [quoteEarly,immediate_eq,menu]
    split
    · apply peak_upper; intro Y y
      apply peak_upper; intro Z z
      apply peak_upper; intro S s
      let f := jointEntry r u v w τ p T R
      let q := peak fun X => peak fun L => peak fun K => peak fun I => f X L K I
      have ub (X : Vec) (b : X ∈ options false) : f X Y Z S ≤ q := by
        exact Nat.le_trans (peak_le _ s) (Nat.le_trans (peak_le (fun K => peak (f X Y K)) z)
          (Nat.le_trans (peak_le (fun L => peak fun K => peak (f X L K)) y)
            (peak_le (fun I => peak fun L => peak fun K => peak (f I L K)) b)))
      have k := Nat.le_trans (joint_mid r u v w τ p T R A Y Z S D Y Z S)
        (Nat.add_le_add (ub A m) (ub D n))
      rw [mid_self,mid_self,mid_self,←Nat.two_mul] at k
      exact Nat.le_of_mul_le_mul_left k (by decide)
    exact Nat.le_refl _

def stage (r u v w : Vec) (B : Choice) (p : Nat) (a : Option Vec) (H L : Trials) :=
  subsets H (quoteEarly r u v (weightAt w (schedule B) L) (schedule B) p a)

def frontPrice (r u v w : Vec) (B : Choice) (x : Vec) (y z t : Option Vec) :=
  stage r u v w B 13 (some x) [] [17,19,23] +
  (stage r u v w B 17 y [13] [19,23] +
  (stage r u v w B 19 z [17,13] [23] +
   stage r u v w B 23 t [19,17,13] []))

theorem early_bound (r u v w : Vec) (B : Choice) (x : Vec) {y z t : Vec} {a b c : Option Vec}
    (hy : holds a y) (hz : holds b z) (ht : holds c t) :
    earlyCost r w (six u v x y z t) B ≤ frontPrice r u v w B x a b c := by
  have step (p : Nat) (H L : Trials) {i : Vec} {d : Option Vec} (m : holds d i) :
      subsets H (fun T R => menu r u v (weightAt w (schedule B) L) (schedule B) p T R i) ≤
        stage r u v w B p d H L := subsets_mono H (fun _ _ _ => wild m ..)
  simp only [Next.earlyCost,first,early,allocate,mid_self,Nat.add_zero]
  exact Nat.add_le_add (step 13 [] [17,19,23] (i := x) (d := some x) rfl)
    (Nat.add_le_add (step 17 [13] [19,23] hy)
      (Nat.add_le_add (step 19 [17,13] [23] hz) (step 23 [19,17,13] [] ht)))

end NDCSGeneral.Q3.Eleven
