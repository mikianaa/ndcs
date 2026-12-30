import NDCSGeneral.Q3.FiveTargets

namespace NDCSGeneral.Q3.Three
open DP Sieve

abbrev Trials := List Nat

def failWt (p : Nat) := 2*p-four p-2
def missWt (p : Nat) := failWt p + 1

def factors (w : Nat → Nat) : Trials → Nat
  | [] => 1
  | p::H => w p * factors w H

theorem factors_cons (w : Nat → Nat) (p : Nat) (H : Trials) :
    factors w (p::H) = w p * factors w H := rfl

theorem factors_perm {H K : Trials} (e : H.Perm K) (w : Nat → Nat) :
    factors w H = factors w K := by
  induction e with
  | nil => rfl
  | cons p _ ih => rw [factors_cons,factors_cons,ih]
  | swap p q H => simp only [factors_cons,Nat.mul_left_comm (w p) (w q)]
  | trans _ _ ih ij => exact ih.trans ij

theorem factors_append (H K : Trials) (w : Nat → Nat) :
    factors w (H++K) = factors w H * factors w K := by
  induction H <;> simp [factors, *,Nat.mul_assoc]

/-- Evaluation of the coefficients of ∏(wᵢ+z) against any test. -/
def poly (w : Nat → Nat) : Trials → (Nat → Nat) → Nat
  | [], g => g 0
  | p::H, g => w p * poly w H g + poly w H (fun j => g (j+1))

def coeff (w : Nat → Nat) : Trials → Nat → Nat
  | [], k => if k=0 then 1 else 0
  | p::H, k => w p * coeff w H k + (if k=0 then 0 else coeff w H (k-1))

variable {H K R T A B : Trials} {w : Nat → Nat}

theorem poly_add (H : Trials) (f g : Nat → Nat) :
    poly w H (fun j => f j + g j) = poly w H f + poly w H g := by
  induction H generalizing f g with
  | nil => rfl
  | cons p H ih =>
    rw [poly,poly,poly,ih,ih (fun j => f (j+1)) (fun j => g (j+1)),Nat.mul_add]
    omega

theorem poly_mul (H : Trials) (c : Nat) (f : Nat → Nat) :
    poly w H (fun j => c*f j) = c*poly w H f := by
  induction H generalizing f with
  | nil => rfl
  | cons p H ih =>
    rw [poly,poly,ih,ih (fun j => f (j+1)),Nat.mul_add,Nat.mul_left_comm c]

theorem poly_mono (H : Trials) {f g : Nat → Nat} (h : ∀ j, f j ≤ g j) :
    poly w H f ≤ poly w H g := by
  induction H generalizing f g with
  | nil => exact h 0
  | cons p H ih =>
    rw [poly,poly]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (ih h)) (ih (fun j => h _))

theorem poly_point (H : Trials) (k : Nat) :
    poly w H (fun j => if j=k then 1 else 0) = coeff w H k := by
  induction H generalizing k with
  | nil => simp [poly,coeff,eq_comm]
  | cons p H ih =>
    rw [poly,coeff,ih]
    cases k with
    | zero =>
      have z := poly_mul (w := w) H 0 (fun _ => 0)
      simp only [Nat.zero_mul] at z
      simp [z]
    | succ k => simp [ih]

theorem poly_trunc (H : Trials) (g : Nat → Nat) (n : Nat) :
    dot (fun j => coeff w H j * g j) (List.replicate n 1) n ≤ poly w H g := by
  have eq (m : Nat) (le : m ≤ n) :
      dot (fun j => coeff w H j * g j) (List.replicate n 1) m =
        poly w H (fun j => if j < m then g j else 0) := by
    induction m with
    | zero =>
      have z := poly_mul (w := w) H 0 g
      simp only [Nat.zero_mul] at z
      simp [dot,z]
    | succ m ih =>
      have e : (fun j => if j < m+1 then g j else 0) = fun j =>
          (if j < m then g j else 0) + g m * (if j=m then 1 else 0) := by
        funext j
        by_cases h : j=m
        · simp [h]
        simp [h,show (j<m+1) = (j<m) by apply propext; omega]
      rw [e,poly_add,poly_mul,poly_point,dot,ih (by omega)]
      simp [DP.read,show m<n by omega,Nat.mul_comm]
  rw [eq n (Nat.le_refl _)]
  apply poly_mono
  intro j; split <;> omega

theorem poly_perm (e : H.Perm K) (g : Nat → Nat) : poly w H g = poly w K g := by
  induction e generalizing g with
  | nil => rfl
  | cons p e ih => rw [poly,poly,ih,ih]
  | swap p q L =>
    simp only [poly,Nat.mul_add,Nat.mul_left_comm (w p) (w q)]
    omega
  | trans _ _ ih ij => exact (ih g).trans (ij g)

def First (w : Nat → Nat) : Trials → Trials → Prop
  | [], _ => True
  | a::L, B => (∀ t ∈ L++B, w a ≤ w t) ∧ First w L B

/-- Erasing the k smallest denominators gives the least remaining odds.
The constant factor is taken over *all* trials. This holds for every
nonnegative test, in particular for each individual coefficient. -/
theorem erase_first (ord : First w A B) (e : (A++B).Perm (T++R))
    (size : T.length = A.length) (g : Nat → Nat) :
    factors w A * poly w B g ≤ factors w T * poly w R g := by
  induction A generalizing T R with
  | nil =>
    simp only [List.length_nil,List.length_eq_zero_iff] at size
    subst T
    simp only [List.nil_append] at e
    rw [poly_perm e]; exact Nat.le_refl _
  | cons a A ih =>
    rw [First] at ord
    rw [List.cons_append] at e
    have m := e.mem_iff.mp (List.mem_cons_self ..)
    rcases List.mem_append.mp m with mt|mr
    · have h := List.perm_cons_erase mt
      have v := e.trans (h.append_right R)
      rw [List.cons_append] at v
      have z := ih ord.2 (List.Perm.cons_inv v) (by
        rw [h.length_eq,List.length_cons,List.length_cons] at size; omega)
      rw [factors_perm h,factors_cons,factors_cons,Nat.mul_assoc,Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ z
    · cases T with
      | nil => simp at size
      | cons t T =>
        have h := List.perm_cons_erase mr
        have v := e.trans ((h.append_left (t::T)).trans
          (List.perm_middle (a := a) (l₁ := t::T) (l₂ := R.erase a)))
        have u := List.Perm.cons_inv v
        have lt := ord.1 t (u.mem_iff.mpr (by simp))
        have z := ih ord.2 (u.trans (List.perm_middle.symm))
          (by simpa using size)
        rw [poly_perm h,factors_cons,factors_cons,Nat.mul_assoc]
        apply Nat.le_trans (Nat.mul_le_mul_left _ z)
        rw [poly,poly]
        have l := Nat.mul_le_mul_right (factors w T * poly w (R.erase a) (fun j => g (j+1))) lt
        grind

end NDCSGeneral.Q3.Three
