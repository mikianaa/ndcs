import NDCSGeneral.Q3.ExactEleven

namespace NDCSGeneral.Q3.Pure
open DP Three Sieve Grid Twenty

def fail10 (τ : Nat → Nat) (p : Nat) := 10*p-τ p-10

/-- Evaluate the omitted-success polynomial against an arbitrary test. -/
def skipLaw (τ : Nat → Nat) : Trials → (Nat → Nat) → Nat
  | [], g => g 0
  | p::X, g => 5*skipLaw τ X (fun l => g (l+1)) + fail10 τ p * skipLaw τ X g

theorem skip_add (τ : Nat → Nat) (H : Trials) (f g : Nat → Nat) :
    skipLaw τ H (fun k => f k + g k) = skipLaw τ H f + skipLaw τ H g := by
  induction H generalizing f g with
  | nil => rfl
  | cons p H ih =>
    rw [skipLaw,skipLaw,skipLaw,ih (fun k => f (k+1)) (fun k => g (k+1)),ih,
      Nat.mul_add,Nat.mul_add (fail10 τ p)]
    omega

theorem skip_mul (τ : Nat → Nat) (H : Trials) (c : Nat) (f : Nat → Nat) :
    skipLaw τ H (fun k => c*f k) = c*skipLaw τ H f := by
  induction H generalizing f with
  | nil => rfl
  | cons p H ih =>
    rw [skipLaw,skipLaw,ih,ih,Nat.mul_add c,Nat.mul_left_comm 5 c,Nat.mul_left_comm (fail10 τ p) c]

def select10 (τ : Nat → Nat) (H : Trials) (F : Pay) :=
  subsets H (fun T R => 5^T.length * skipLaw τ R (fun l => F (T.length+l) (factors id T)))

theorem select_add (τ : Nat → Nat) (H : Trials) (F G : Pay) :
    select10 τ H (fun j d => F j d + G j d) = select10 τ H F + select10 τ H G := by
  simp only [select10,skip_add,Nat.mul_add,subsets_add]

theorem select_mul (τ : Nat → Nat) (H : Trials) (c : Nat) (F : Pay) :
    select10 τ H (fun j d => c*F j d) = c*select10 τ H F := by
  simp only [select10,skip_mul,Nat.mul_left_comm _ c,subsets_mul]

theorem select_cons (τ : Nat → Nat) (H : Trials) (p : Nat) (F : Pay) :
    select10 τ (p::H) F = 5*select10 τ H (fun j d => F (j+1) (d*p)) +
      5*select10 τ H (fun j d => F (j+1) d) + fail10 τ p*select10 τ H F := by
  unfold select10
  rw [subsets]
  simp only [skipLaw,List.length_cons,factors_cons,id_eq,Nat.mul_comm p,Nat.succ_add,
    Nat.add_succ,Nat.add_zero,Nat.pow_succ',Nat.mul_add,Nat.mul_assoc,
    Nat.mul_left_comm (5^_) 5,Nat.mul_left_comm (5^_) (fail10 τ p),subsets_add,subsets_mul]
  omega

def onePivot (τ : Nat → Nat) (F : Score) (p : Nat) (H : Trials) :=
  subsets H (fun T R => 5^T.length *
    skipLaw τ R (fun l => F p (T.length+l) (factors id T*p)))

theorem expand10 (τ : Nat → Nat) (H X : Trials) (p : Nat) (F : Score) :
    select10 τ H (sift τ F (p::X)) = baseDen τ X * onePivot τ F p H +
      select10 τ (p::H) (sift τ F X) := by
  rw [select_cons,show sift τ F (p::X) = fun j d => baseDen τ X * F p j (d*p) +
      5*sift τ F X (j+1) (d*p) + 5*sift τ F X (j+1) d +
      fail10 τ p*sift τ F X j d by
        funext j d; rw [sift,Nat.mul_comm (baseDen τ X)]; rfl]
  rw [select_add,select_add,select_add,select_mul,select_mul,select_mul,select_mul]
  unfold onePivot select10
  ac_rfl

/-- Split at any depth. H is in reverse chronological order. -/
def prefix10 (τ : Nat → Nat) (F : Score) (Y : Trials) : Trials → Trials → Nat
  | [], H => select10 τ H (sift τ F Y)
  | p::X, H => baseDen τ (X++Y)*onePivot τ F p H + prefix10 τ F Y X (p::H)

theorem full10 (τ : Nat → Nat) (F : Score) (X Y H : Trials) :
    select10 τ H (sift τ F (X++Y)) = prefix10 τ F Y X H := by
  induction X generalizing H with
  | nil => rfl
  | cons p X ih => rw [List.cons_append,expand10,prefix10,ih]

def Adaptive (r : Nat) (w : Nat → Nat) (M : Nat) :=
  let m := 11-w 11
  let v := w 77
  ∀ n, M ≤ 11+n → ∀ τ, legal τ (strip 11 n) → ∀ X Y, X++Y = strip 11 n →
    (r*m-v)*baseDen τ (strip 11 n) ≤ prefix10 τ (score r m v τ w) Y X []

theorem adapt {r M : Nat} {w : Nat → Nat} (h : Need r w M) : Adaptive r w M := by
  intro n l τ t X Y eq
  rw [←full10,eq]
  simpa [select10,subsets,skipLaw,factors] using h n l τ t

def AllAdaptive (r : Vec) (F G : Choice) (M : Nat) :=
  Adaptive r.a (midway F G Vec.a) M ∧ Adaptive r.b (midway F G Vec.b) M ∧
  Adaptive r.c (midway F G Vec.c) M ∧ Adaptive r.d (midway F G Vec.d) M

theorem adaptive {r : Vec} {F G : Choice} {M : Nat} (h : AllNeed r F G M) :
    AllAdaptive r F G M :=
  ⟨adapt h.1,adapt h.2.1,adapt h.2.2.1,adapt h.2.2.2⟩

end NDCSGeneral.Q3.Pure
