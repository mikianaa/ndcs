import NDCSGeneral.Q3.SevenJoint
import NDCSGeneral.Q3.EmptyFinish

namespace NDCSGeneral.Q3.Twelve
open Forward

structure RemainingQ : Prop where
  packing : ∀ s b, LocalData s b → Covers s → ∃ p, Pair s b p

theorem inputs (i : RemainingQ) : Eleven.RemainingQ :=
  ⟨i.packing,fun s b l p d bar _ => seven s b l p d bar,
    fun s b r l _ none => empty s b r l none⟩

theorem q3_reduced (h : Eleven.RemainingP6) (i : RemainingQ) : Target :=
  Eleven.q3_reduced h (inputs i)

/-- A concrete finite tuple of classes with distinct squarefree moduli. -/
theorem indexed {n : Nat} (q : Target) (d : Fin n → Nat) (a : Fin n → Int)
    (distinct : ∀ i j, d i = d j → i = j)
    (gt : ∀ i, 1 < d i) (sq : ∀ i k, k*k ∣ d i → k=1)
    (cov : ∀ x : Int, ∃ i, x % (d i : Int) = a i % (d i : Int)) :
    ∃ i j, i ≠ j ∧ d i ≠ d j ∧ (Nat.gcd (d i) (d j) = 2 ∨ Nat.gcd (d i) (d j) = 3) ∧
      ∃ x : Int, x % (d i : Int) = a i % (d i : Int) ∧ x % (d j : Int) = a j % (d j : Int) := by
  classical
  let r (m : Nat) := if h : ∃ i, d i = m then a (Classical.choose h) else 0
  have val (i : Fin n) : r (d i) = a i := by
    have ex : ∃ j, d j = d i := ⟨i,rfl⟩
    simp only [r,dif_pos ex,distinct _ _ (Classical.choose_spec ex)]
  have large : ∀ m ∈ List.ofFn d, 1 < m := by
    intro m mem
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp mem
    exact gt i
  have free : ∀ m ∈ List.ofFn d, ∀ k : Nat, k*k ∣ m → k=1 := by
    intro m mem
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp mem
    exact sq i
  have cover : ∀ x : Int, ∃ m ∈ List.ofFn d, x % (m : Int) = r m % (m : Int) := by
    intro x
    obtain ⟨i,h⟩ := cov x
    exact ⟨d i,List.mem_ofFn.mpr ⟨i,rfl⟩,by rw [val]; exact h⟩
  obtain ⟨m,hm,l,hl,ne,g,x,u,v⟩ := Nine.finite_cover q (List.ofFn d) r
    ⟨List.ofFn d,fun _ z => z⟩ large free cover
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hm
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hl
  rw [val] at u v
  exact ⟨i,j,fun h => ne (congrArg d h),ne,g,x,u,v⟩
theorem finite_reduced {α : Type} [Membership Nat α] (h : Eleven.RemainingP6) (i : RemainingQ)
    (D : α) (a : Nat → Int) (finite : ∃ L : List Nat, ∀ d ∈ D, d ∈ L)
    (gt : ∀ d ∈ D, 1 < d) (sq : ∀ d ∈ D, ∀ k : Nat, k*k ∣ d → k=1)
    (cov : ∀ x : Int, ∃ d ∈ D, x % (d : Int) = a d % (d : Int)) :
    ∃ d ∈ D, ∃ e ∈ D, d ≠ e ∧ (Nat.gcd d e = 2 ∨ Nat.gcd d e = 3) ∧
      ∃ x : Int, x % (d : Int) = a d % (d : Int) ∧ x % (e : Int) = a e % (e : Int) :=
  Nine.finite_cover (q3_reduced h i) D a finite gt sq cov
end NDCSGeneral.Q3.Twelve
