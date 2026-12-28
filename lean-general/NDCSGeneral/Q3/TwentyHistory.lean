import NDCSGeneral.Q3.TwentyLower

namespace NDCSGeneral.Q3.Twenty
open DP Sieve Three

def failWt (p : Nat) := 2*p-policy p-2
def missWt (p : Nat) := failWt p + 1

theorem selected_law (H : Trials) (g : Nat → Nat) :
    subsets H (fun T R => factors missWt R * g T.length) = poly missWt H g := by
  induction H generalizing g with
  | nil => simp [subsets,factors,poly]
  | cons p H ih =>
    rw [subsets,poly]
    simp only [List.length_cons,factors_cons,Nat.mul_assoc]
    rw [subsets_mul,ih,ih (fun j => g (j+1)),Nat.add_comm]

def history (H : Trials) (F : Pay) :=
  subsets H (fun T R => poly failWt R (fun l => F (T.length+l) (factors id T)))

theorem history_add (H : Trials) (F G : Pay) :
    history H (fun j d => F j d + G j d) = history H F + history H G := by
  simp only [history,poly_add,subsets_add]

theorem history_mul (H : Trials) (c : Nat) (F : Pay) :
    history H (fun j d => c*F j d) = c*history H F := by
  simp only [history,poly_mul,subsets_mul]

theorem history_cons (H : Trials) (p : Nat) (F : Pay) :
    history (p::H) F = history H (fun j d => F (j+1) (d*p)) +
      history H (fun j d => F (j+1) d) + failWt p * history H F := by
  unfold history
  rw [subsets]
  simp only [poly,List.length_cons,factors_cons,id_eq,Nat.mul_comm p,Nat.succ_add,
    Nat.add_succ,Nat.add_zero,subsets_add,subsets_mul]
  omega

def pivot (F : Score) (p : Nat) (H : Trials) :=
  history H (fun j d => F p j (d*p))

theorem thin_step (H X : Trials) (p : Nat) (F : Score) :
    history H (thin policy F (p::X)) =
      den policy X * pivot F p H + history (p::H) (thin policy F X) := by
  rw [history_cons,show thin policy F (p::X) = fun j d => den policy X * F p j (d*p) +
      thin policy F X (j+1) (d*p) + thin policy F X (j+1) d +
      failWt p * thin policy F X j d by
        funext j d; rw [thin,Nat.mul_comm (den policy X)]; rfl]
  rw [history_add,history_add,history_add,history_mul,history_mul]
  unfold pivot
  ac_rfl

theorem factors_mono (H : Trials) : factors failWt H ≤ factors missWt H := by
  induction H with
  | nil => exact Nat.le_refl _
  | cons p H ih => exact Nat.mul_le_mul (Nat.le_succ _) ih

theorem miss_pos (H : Trials) : 0 < factors missWt H := by
  induction H with
  | nil => exact Nat.zero_lt_one
  | cons p H ih => exact Nat.mul_pos (Nat.succ_pos _) ih

/-- One lower test per selection size, uniform in the actual selected product. -/
theorem history_lower (H : Trials) (F : Pay) (g : Nat → Nat)
    (lo : ∀ T R, H.Perm (T++R) → g T.length ≤
      factors failWt T * poly failWt R (fun l => F (T.length+l) (factors id T))) :
    poly missWt H g ≤ factors missWt H * history H F := by
  rw [←selected_law,history,←subsets_mul]
  apply subsets_mono
  intro T R e
  rw [factors_perm e,factors_append,Nat.mul_comm (factors missWt T),Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.le_trans (lo T R e) (Nat.mul_le_mul_right _ (factors_mono T)))

def firstOK : Trials → Trials → Bool
  | [], _ => true
  | a::A, B => (A++B).all (fun t => decide (failWt a ≤ failWt t)) && firstOK A B

theorem first_sound (A B : Trials) (ok : firstOK A B) : First failWt A B := by
  induction A with
  | nil => trivial
  | cons a A ih =>
    simp only [firstOK,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
    exact ⟨ok.1,ih ok.2⟩


end NDCSGeneral.Q3.Twenty
