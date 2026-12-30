import NDCSGeneral.Q3.Pass09

namespace NDCSGeneral.Q3.Nine

theorem list_bound (D : List Nat) : ∃ N, ∀ d ∈ D, d ≤ N := by
  induction D with
  | nil => exact ⟨0,by simp⟩
  | cons p D ih =>
    obtain ⟨n,h⟩ := ih
    refine ⟨p+n,?_⟩
    intro d m
    rcases List.mem_cons.mp m with rfl|t
    · omega
    have := h d t
    omega

/-- The membership relation specifies the moduli. The enumeration only
witnesses finiteness and may list an element more than once. -/
theorem finite_cover {α : Type} [Membership Nat α] (q : Target)
    (D : α) (a : Nat → Int) (finite : ∃ L : List Nat, ∀ d ∈ D, d ∈ L)
    (gt : ∀ d ∈ D, 1 < d) (sq : ∀ d ∈ D, ∀ k : Nat, k*k ∣ d → k=1)
    (cov : ∀ x : Int, ∃ d ∈ D, x % (d : Int) = a d % (d : Int)) :
    ∃ d ∈ D, ∃ e ∈ D, d ≠ e ∧ (Nat.gcd d e = 2 ∨ Nat.gcd d e = 3) ∧
      ∃ x : Int, x % (d : Int) = a d % (d : Int) ∧ x % (e : Int) = a e % (e : Int) := by
  obtain ⟨L,m⟩ := finite
  obtain ⟨N,h⟩ := list_bound L
  let s : Family := ⟨fun d => d ∈ D,a,⟨N,fun d t => h d (m d t)⟩,gt,sq⟩
  obtain ⟨x,t⟩ := q s cov
  rcases t with ⟨d,e,i,j,u,v,g,k⟩|⟨d,e,i,j,u,v,g,k⟩
  · exact ⟨d,i,e,j,u,.inl v,x,g,k⟩
  exact ⟨d,i,e,j,u,.inr v,x,g,k⟩

theorem finite_reduced (h : RemainingP6) (i : RemainingQ) (D : List Nat) (a : Nat → Int)
    (gt : ∀ d ∈ D, 1 < d) (sq : ∀ d ∈ D, ∀ k : Nat, k*k ∣ d → k=1)
    (cov : ∀ x : Int, ∃ d ∈ D, x % (d : Int) = a d % (d : Int)) :
    ∃ d ∈ D, ∃ e ∈ D, d ≠ e ∧ (Nat.gcd d e = 2 ∨ Nat.gcd d e = 3) ∧
      ∃ x : Int, x % (d : Int) = a d % (d : Int) ∧ x % (e : Int) = a e % (e : Int) :=
  finite_cover (q3_reduced h i) D a ⟨D,fun _ m => m⟩ gt sq cov

end NDCSGeneral.Q3.Nine
