import NDCSGeneral.Q3.Invoice

namespace NDCSGeneral.Q3.DP
open Sieve Three

variable {P X Y : List Nat} {p a b q W k : Nat} {U : Slots} {t : Bool} {w : Wallet}

def Budget (a q : Nat) (X : List Nat) (k : Nat) (w : Wallet) :=
  k ≤ w.best ∧ (q ∈ X → k ≤ w.lower) ∧ (a ∈ X → k ≤ w.plain)

theorem budget_step (aq : a < q) (ord : ∀ r ∈ X, p < r)
    (h : Budget a q (p::X) k w) :
    Budget a q X (k + actual t a q p w.tr) (spend t p w) := by
  unfold Budget at *
  simp only [List.mem_cons] at h
  simp only [actual,spend]
  by_cases ep : p=q
  · subst p
    have nq : q ∉ X := fun m => Nat.lt_irrefl _ (ord q m)
    have na : a ∉ X := fun m => Nat.lt_asymm aq (ord a m)
    simp only [if_true,nq,na]
    grind
  by_cases ea : p=a
  · subst p
    have na : a ∉ X := fun m => Nat.lt_irrefl _ (ord a m)
    simp only [if_neg ep,if_true,na]
    grind
  rw [if_neg ep,if_neg ea]
  grind

def Ready (P X : List Nat) :=
  P.Nodup ∧ (∀ r ∈ P, Leaf r) ∧ (∀ r ∈ X, Leaf r) ∧
  (∀ r ∈ P, ∀ x ∈ X, r < x) ∧ X.Pairwise (· < ·) ∧ 5 ∈ P++X ∧ 7 ∈ P++X

theorem ready_front (h : Ready P X) : Front P := by
  obtain ⟨n,l,_,ord,_,f,g⟩ := h
  refine ⟨n,l,?_⟩
  intro r m
  have hr := l r m
  have := hr.1
  have := hr.ordinary.2.2.1
  constructor
  · exact (List.mem_append.mp f).resolve_right fun e => by have := ord r m 5 e; omega
  intro ne
  exact (List.mem_append.mp g).resolve_right fun e => by have := ord r m 7 e; omega

theorem ready_next (h : Ready P (p::X)) : Ready (p::P) X := by
  obtain ⟨nd,pr,le,ord,o,f,g⟩ := h
  obtain ⟨lt,o⟩ := List.pairwise_cons.mp o
  have np : p ∉ P := fun e => Nat.lt_irrefl _ (ord p e p (by simp))
  refine ⟨List.nodup_cons.mpr ⟨np,nd⟩,?_,fun r e => le r (List.mem_cons_of_mem _ e),?_,o,?_,?_⟩
  · intro r m
    rcases List.mem_cons.mp m with rfl|m
    · exact le _ (by simp)
    exact pr r m
  · intro r m x e
    rcases List.mem_cons.mp m with rfl|m
    · exact lt x e
    exact ord r m x (List.mem_cons_of_mem _ e)
  · simp only [List.mem_append,List.mem_cons] at f ⊢; grind
  simp only [List.mem_append,List.mem_cons] at g ⊢; grind

theorem envelope_step (τ v : Nat → Nat) :
    mass τ P (envelope τ v (p::X)) =
      den τ X * mass τ P (fun S => 2*capacity v S p-τ p) +
      mass τ (p::P) (envelope τ v X) := by
  rw [←scale,mass,←plus]
  apply agree
  intro S _
  rw [envelope,Nat.add_assoc,Nat.mul_comm (2*capacity v S p-τ p)]

theorem trajectory (req : Required U t a b q) (h : Ready P X)
    (tr : Tracks P W w.tr) (bu : Budget a q X k w) :
    let out := walk t X w
    W*mass duo P (envelope duo (copies [1,3,6] U) X) + den duo P*den duo X*k ≤
      den duo P*den duo X*out.best ∧ Tracks (X.reverse++P) W out.tr := by
  induction X generalizing P w k with
  | nil =>
    have e : envelope duo (copies [1,3,6] U) [] = fun _ => 0 := by funext; rfl
    simpa [walk,e,zero_mass,tr,den] using Nat.mul_le_mul_left (den duo P) bu.1
  | cons p X ih =>
    have hp := h.2.2.1 p (by simp)
    have lt := (List.pairwise_cons.mp h.2.2.2.2.1).1
    have ord : ∀ r ∈ P, r < p := fun r m => h.2.2.2.1 r m p (by simp)
    have np : p ∉ P := fun m => Nat.lt_irrefl _ (ord p m)
    have pay := actual_bound req hp tr (ready_front h) ord
    obtain ⟨res,post⟩ := ih (ready_next h) (w := spend t p w)
      (tracks_move tr np hp ord) (budget_step req.aq lt bu)
    refine ⟨?_,by simpa only [walk,List.reverse_cons,List.append_assoc,List.singleton_append] using post⟩
    simp only [walk,envelope_step,den]
    rw [den] at res
    rw [Nat.mul_add,Nat.mul_left_comm W, Nat.add_right_comm]
    apply Nat.le_trans (Nat.add_le_add_right
      (Nat.add_le_add_right (Nat.mul_le_mul_left (den duo X) pay) _) _)
    rw [Nat.mul_add _ k] at res
    exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans res (Nat.le_of_eq (by ac_rfl)))

theorem walk_append (t : Bool) (X Y : List Nat) (w : Wallet) :
    walk t (X++Y) w = walk t Y (walk t X w) := by
  induction X generalizing w <;> simp [walk, *]

end NDCSGeneral.Q3.DP
