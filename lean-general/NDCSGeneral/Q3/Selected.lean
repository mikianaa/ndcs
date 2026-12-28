import NDCSGeneral.Q3.Erasure

namespace NDCSGeneral.Q3.Three
open DP Sieve

abbrev Pay := Nat → Nat → Nat
abbrev PairTest := Trials → Trials → Nat

/-- T contains exactly the selected positions, R the complement. -/
def subsets : Trials → PairTest → Nat
  | [], F => F [] []
  | p::H, F => subsets H (fun T R => F (p::T) R) + subsets H (fun T R => F T (p::R))

theorem subsets_add (H : Trials) (F G : PairTest) :
    subsets H (fun T R => F T R + G T R) = subsets H F + subsets H G := by
  induction H generalizing F G with
  | nil => rfl
  | cons p H ih =>
    rw [subsets,subsets,subsets,ih (fun T R => F (p::T) R) (fun T R => G (p::T) R),
      ih (fun T R => F T (p::R)) (fun T R => G T (p::R))]
    omega

theorem subsets_mul (H : Trials) (c : Nat) (F : PairTest) :
    subsets H (fun T R => c*F T R) = c*subsets H F := by
  induction H generalizing F with
  | nil => rfl
  | cons p H ih =>
    rw [subsets,subsets,ih (fun T R => F (p::T) R),ih (fun T R => F T (p::R)),Nat.mul_add]

theorem subsets_mono (H : Trials) {F G : PairTest}
    (h : ∀ T R, H.Perm (T++R) → F T R ≤ G T R) : subsets H F ≤ subsets H G := by
  induction H generalizing F G with
  | nil => exact h [] [] (.refl _)
  | cons p H ih =>
    rw [subsets,subsets]
    exact Nat.add_le_add (ih (fun T R e => h _ _ (e.cons p)))
      (ih (fun T R e => h _ _ ((e.cons p).trans List.perm_middle.symm)))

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
    history H (thin four F (p::X)) =
      den four X * pivot F p H + history (p::H) (thin four F X) := by
  rw [history_cons,show thin four F (p::X) = fun j d => den four X * F p j (d*p) +
      thin four F X (j+1) (d*p) + thin four F X (j+1) d +
      failWt p * thin four F X j d by
        funext j d; rw [thin,Nat.mul_comm (den four X)]; rfl]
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

end NDCSGeneral.Q3.Three
