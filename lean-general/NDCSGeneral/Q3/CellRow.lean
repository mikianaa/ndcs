import NDCSGeneral.Q3.CellLaw

namespace NDCSGeneral.Q3.Cells
open DP Sieve Three Classical
variable {s : Family} {b c d e r z : Int}

noncomputable def row (s : Family) (b r : Int) (k p : Nat) (S : List Nat) :=
  let a := 2^S.length + capacity (more s b r) S p
  k*(2*a-schedule p) + (2*(a+capacity (pool s r) S p)-schedule p)

theorem hit_exact (s : Family) (b r c : Int) (p : Nat) (S : List Nat) :
    hit s b r c p S =
      2*(2^S.length + capacity (more s b r) S p + capacity (col s b r c) S p)-schedule p := by
  unfold hit profile
  rw [cap_add (fun u => 1+more s b r u) (col s b r c),
    cap_add (fun _ => 1) (more s b r),constant_cap,Nat.mul_one]

theorem col_cap (s : Family) (b r : Int) (cd : c%5 ≠ d%5) (ce : c%5 ≠ e%5) (de : d%5 ≠ e%5)
    (p : Nat) (S : List Nat) :
    capacity (col s b r c) S p + capacity (col s b r d) S p + capacity (col s b r e) S p ≤
    capacity (pool s r) S p := by
  rw [←cap_add,←cap_add]
  exact capacity_order (columns s b r cd ce de) S p

theorem row2 (s : Family) (b r : Int) (cd : c%5 ≠ d%5) (p : Nat) (S : List Nat) :
    hit s b r c p S + hit s b r d p S ≤ row s b r 1 p S := by
  have aux : ∃ e : Int, c%5 ≠ e%5 ∧ d%5 ≠ e%5 := by
    by_cases a : d%5 = (c+1)%5
    · exact ⟨c+2,by omega,by omega⟩
    exact ⟨c+1,by omega,a⟩
  obtain ⟨e,ce,de⟩ := aux
  have := col_cap s b r cd ce de p S
  rw [hit_exact,hit_exact]
  simp only [row]
  omega

theorem row3 (s : Family) (b r : Int) (cd : c%5 ≠ d%5) (ce : c%5 ≠ e%5) (de : d%5 ≠ e%5)
    (p : Nat) (S : List Nat) :
    hit s b r c p S + hit s b r d p S + hit s b r e p S ≤ row s b r 2 p S := by
  have := col_cap s b r cd ce de p S
  rw [hit_exact,hit_exact,hit_exact]
  simp only [row]
  omega

theorem tab_plus (f g : Nat → Test) : tab (fun p S => f p S + g p S) = tab f + tab g :=
  bill_add .. 

theorem tab_mono {f g : Nat → Test} (h : ∀ p, Leaf p → ∀ S, (∀ q ∈ S, Leaf q) → f p S ≤ g p S) :
    tab f ≤ tab g := by
  have pr : ∀ p ∈ front, Leaf p :=
    fun _ m => ⟨(strip_mem.mp m).2.2.1,(strip_mem.mp m).2.2.2.2⟩
  apply bill_mono
  intro p hp S hs
  exact h p (pr p hp) S (fun q m => pr q ((hs q m).resolve_left (by simp)))

noncomputable def survivors (s : Family) (b r : Int) : List Int := by
  classical
  exact digits.filter (fun c => decide (Survives s b r c))

theorem surv_mem {L : List Int} (eq : survivors s b r = L) :
    L.Nodup ∧ ∀ c ∈ L, c%5=c ∧ Survives s b r c := by
  subst L
  refine ⟨(List.filter_sublist).nodup (show digits.Nodup by decide),?_⟩
  intro c m
  obtain ⟨a,h⟩ := List.mem_filter.mp m
  exact ⟨(show ∀ c ∈ digits, c%5=c by simp [digits]) c a,of_decide_eq_true h⟩

theorem pay_two (h : Paid s b) (size : 2 ≤ width s b r) :
    2*due ≤ weight*tab (row s b r 1) := by
  change 2 ≤ (survivors s b r).length at size
  obtain ⟨c,d,L,eq⟩ : ∃ c d L, survivors s b r = c::d::L := by
    generalize survivors s b r = M at *
    cases M with
    | nil => simp_all
    | cons x X => cases X <;> simp_all
  obtain ⟨nd,u⟩ := surv_mem eq
  obtain ⟨ec,hc⟩ := u c (by simp)
  obtain ⟨ed,hd⟩ := u d (by simp)
  have ne : c%5 ≠ d%5 := by rw [ec,ed]; exact fun e => (List.nodup_cons.mp nd).1 (by simp [e])
  have lo := Nat.add_le_add (h _ _ hc) (h _ _ hd)
  rw [←Nat.mul_add,←tab_plus,←Nat.two_mul] at lo
  exact Nat.le_trans lo (Nat.mul_le_mul_left _ (tab_mono (fun p _ S _ => row2 s b r ne p S)))

theorem pay_three (h : Paid s b) (size : width s b r = 3) :
    3*due ≤ weight*tab (row s b r 2) := by
  change (survivors s b r).length = 3 at size
  obtain ⟨c,d,e,eq⟩ : ∃ c d e, survivors s b r = [c,d,e] := by
    generalize survivors s b r = L at *
    cases L with
    | nil => simp at size
    | cons c L =>
      cases L with
      | nil => simp at size
      | cons d L =>
        cases L with
        | nil => simp at size
        | cons e L => simp at size; exact ⟨c,d,e,by simp [size]⟩
  obtain ⟨nd,u⟩ := surv_mem eq
  obtain ⟨ec,hc⟩ := u c (by simp)
  obtain ⟨ed,hd⟩ := u d (by simp)
  obtain ⟨ee,he⟩ := u e (by simp)
  simp at nd
  have hi := tab_mono (fun p _ S _ => row3 s b r
    (show c%5 ≠ d%5 by rw [ec,ed]; grind)
    (show c%5 ≠ e%5 by rw [ec,ee]; grind)
    (show d%5 ≠ e%5 by rw [ed,ee]; grind) p S)
  rw [tab_plus,tab_plus] at hi
  apply Nat.le_trans _ (Nat.mul_le_mul_left weight hi)
  rw [Nat.mul_add,Nat.mul_add]
  have := h _ _ hc; have := h _ _ hd; have := h _ _ he
  omega

end NDCSGeneral.Q3.Cells
