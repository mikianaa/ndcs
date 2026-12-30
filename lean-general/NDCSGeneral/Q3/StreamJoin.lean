import NDCSGeneral.Q3.StreamProof

namespace NDCSGeneral.Q3.Stream
open DP Three

def merge (X : Trials) (D E : Deep.Book) : Deep.Book :=
  fun p => if p ∈ X then D p else E p

variable {X Y H : Trials} {D E : Deep.Book} {t m : Nat}

theorem adjust (ok : validBook D t m X H) (h : ∀ p ∈ X, D p = E p) :
    validBook E t m X H := by
  induction X generalizing H with
  | nil => rfl
  | cons p X ih =>
    rw [validBook,Bool.and_eq_true] at ok ⊢
    refine ⟨?_,ih ok.2 (fun q k => h q (List.mem_cons_of_mem _ k))⟩
    unfold funded
    rw [←h p (by simp)]
    exact ok.1

theorem cat (a : validBook D t m X H) (b : validBook D t m Y (X.reverse++H)) :
    validBook D t m (X++Y) H := by
  induction X generalizing H with
  | nil => exact b
  | cons p X ih =>
    rw [validBook,Bool.and_eq_true] at a
    rw [List.cons_append,validBook,Bool.and_eq_true]
    exact ⟨a.1,ih a.2 (by simpa using b)⟩

theorem join (a : validBook D t m X H) (b : validBook E t m Y (X.reverse++H))
    (nd : (X++Y).Nodup) : validBook (merge X D E) t m (X++Y) H := by
  apply cat
  · exact adjust a (fun p hp => (if_pos hp).symm)
  have dis : ∀ p ∈ Y, p ∉ X := by
    clear a b
    induction X with
    | nil => simp
    | cons p X ih =>
      rw [List.cons_append,List.nodup_cons,List.mem_append,not_or] at nd
      intro q h g
      rcases List.mem_cons.mp g with rfl|k
      · exact nd.1.2 h
      exact ih nd.2 q h k
  exact adjust b (fun p hp => (if_neg (dis p hp)).symm)

end NDCSGeneral.Q3.Stream
