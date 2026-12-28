import NDCSGeneral.Q3.Groups
import NDCSGeneral.Q3.Result

namespace NDCSGeneral.Q3.DP
open Sieve Three

def duo (p : Nat) :=
  if p ≤ 4096 then
    if p < 11 then 4 else if p < 19 then 6 else if p < 37 then 16 else
    if p < 71 then 32 else if p < 137 then 64 else if p < 263 then 128 else
    if p < 509 then 256 else 2*p/3
  else sched p

variable {P D : List Nat} {p q a b j k W : Nat}

theorem duo_floor (hp : Leaf p) : 6 ≤ 2*p-duo p ∧ (p ≠ 5 → 10 ≤ 2*p-duo p) := by
  have := hp.1
  have := hp.ordinary.2.2.1
  have := hp.ordinary.2.2.2
  unfold duo
  split
  · repeat' first | omega | split
  rename_i h
  have := (late_d (by omega : 4096 < p)).2
  omega

theorem duo_valid {X : List Nat} (pr : ∀ p ∈ X, Leaf p) : valid duo X := by
  intro p hp
  have := (duo_floor (pr _ hp)).1
  omega

def joint (P D : List Nat) (j : Nat) := mass duo P (gate D (fun i => if i=j then 1 else 0))

theorem joint_miss (miss : ¬ D ⊆ P) : joint P D j = 0 := by
  unfold joint
  rw [←zero_mass (τ := duo) (P := P)]
  apply agree
  intro S hs
  have e : ¬D ⊆ S := fun h => miss (List.Subset.trans h hs.subset)
  simp [gate,e]

theorem joint_single : joint P [a] j = marked duo P a j := by
  apply agree
  intro S _
  by_cases e : a ∈ S <;> simp [gate,e]

theorem joint_comm : joint P [a,b] j = joint P [b,a] j := by
  apply agree
  intro S _
  simp [gate,List.cons_subset,And.comm]

def Front (P : List Nat) :=
  P.Nodup ∧ (∀ p ∈ P, Leaf p) ∧ (∀ p ∈ P, 5 ∈ P ∧ (p ≠ 5 → 7 ∈ P))

theorem single_best (h : Front P) (a j : Nat) : joint P [a] j ≤ joint P [5] j := by
  by_cases ma : a ∈ P
  · rw [joint_single,joint_single]
    exact exchange h.1 (h.2.2 a ma).1 ma (duo_floor (h.2.1 a ma)).1
  rw [joint_miss (by simp [ma])]
  exact Nat.zero_le _

theorem pair_best (h : Front P) (ne : a ≠ b) (j : Nat) :
    joint P [a,b] j ≤ joint P [7,5] j := by
  by_cases sub : [a,b] ⊆ P
  · have ma := sub (by simp : a ∈ [a,b])
    have mb := sub (by simp : b ∈ [a,b])
    have last (x : Nat) (hx : x ∈ P) (nx : x ≠ 5) : joint P [5,x] j ≤ joint P [7,5] j := by
      rw [joint_comm]
      exact gate_swap (D := [5]) h.1 ((h.2.2 x hx).2 nx) hx (by decide) (by simp [nx])
        ((duo_floor (h.2.1 x hx)).2 nx) _
    by_cases e : b=5
    · subst b
      rw [joint_comm]
      exact last a ma ne
    exact Nat.le_trans (gate_swap (D := [b]) h.1 (h.2.2 a ma).1 ma
      (by simp [Ne.symm e]) (by simp [ne]) (duo_floor (h.2.1 a ma)).1 _) (last b mb e)
  rw [joint_miss sub]
  exact Nat.zero_le _

theorem joint_step (np : p ∉ D) :
    joint (p::P) D j = 2*prev (joint P D) j + (2*p-duo p-2)*joint P D j := by
  have e : (fun S => gate D (fun i => if i=j then 1 else 0) (p::S)) =
      gate D (fun i => if i+1=j then 1 else 0) := by
    funext S
    have h : D ⊆ p::S ↔ D ⊆ S := by
      refine ⟨fun u x m => ?_,List.subset_cons_of_subset p⟩
      exact (List.mem_cons.mp (u m)).resolve_left (fun eq => np (eq ▸ m))
    simp [gate,h]
  unfold joint
  rw [extend,e]
  cases j with
  | zero =>
    have eq : gate D (fun i => if i+1=0 then 1 else 0) = fun _ => 0 := by funext; simp [gate]
    rw [eq,zero_mass,prev]
  | succ j => simp [prev]

theorem joint_start (np : p ∉ P) (nm : p ∉ D) :
    joint (p::P) (p::D) j = 2*prev (joint P D) j := by
  unfold joint
  rw [gate_force np nm]
  cases j with
  | zero =>
    have eq : gate D (fun i => if i+1=0 then 1 else 0) = fun _ => 0 := by funext; simp [gate]
    rw [eq,zero_mass,prev]
  | succ j => simp [prev]

structure Trio where
  all : State
  one : List Nat
  two : List Nat
deriving DecidableEq

def seed (W : Nat) : Trio := ⟨start W lastBin,List.replicate 23 0,List.replicate 23 0⟩

def move (p : Nat) (s : Trio) : Trio :=
  let d := 2*p-duo p
  ⟨step lastBin d s.all,
    if p=5 then conv d 0 0 s.all.law else conv d (d-2) 0 s.one,
    if p=7 then conv d 0 0 s.one else conv d (d-2) 0 s.two⟩

structure Tracks (P : List Nat) (W : Nat) (s : Trio) : Prop where
  all : Bounds duo P W lastBin s.all
  one : Below W (den duo P) lastBin (joint P [5]) s.one
  two : Below W (den duo P) lastBin (joint P [7,5]) s.two

theorem tracks_seed : Tracks [] W (seed W) := by
  refine ⟨initial,⟨rfl,?_⟩,⟨rfl,?_⟩⟩ <;> intro j _ <;> simp [joint,mass,gate]

theorem tracks_move {s : Trio} (h : Tracks P W s) (np : p ∉ P) (hp : Leaf p)
    (ord : ∀ r ∈ P, r < p) : Tracks (p::P) W (move p s) := by
  have hd : 2 ≤ 2*p-duo p := Nat.le_trans (by decide) (duo_floor hp).1
  have first : marked duo P 5 = joint P [5] := funext fun _ => joint_single.symm
  refine ⟨advance h.all hd,?_,?_⟩
  · rw [show joint (p::P) [5] = marked duo (p::P) 5 from funext fun _ => joint_single]
    by_cases e : p=5
    · subst p; exact mark_start h.all.law hd np
    have z := h.one
    rw [←first] at z
    simpa only [move,if_neg e] using mark_next z hd (Ne.symm e)
  by_cases e : p=7
  · subst p
    rw [show joint (7::P) [7,5] = _ from funext fun j =>
      joint_start (D := [5]) (j := j) np (by decide),den]
    simpa [move] using convolve (d := 2*7-duo 7) h.one (by omega) 0
  by_cases f : p=5
  · subst p
    refine ⟨by simp [move,conv_len,h.two.1],?_⟩
    intro j _
    have no : 7 ∉ P := fun h => Nat.not_lt_of_ge (by decide : 5 ≤ 7) (ord 7 h)
    rw [joint_miss (by simp [no,List.cons_subset])]
    simp
  rw [show joint (p::P) [7,5] = _ from funext fun j =>
    joint_step (p := p) (P := P) (D := [7,5]) (j := j) (by simp [e,f]),den]
  simpa only [move,if_neg e] using convolve (d := 2*p-duo p) h.two (by omega) (2*p-duo p-2)

end NDCSGeneral.Q3.DP
