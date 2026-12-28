import NDCSGeneral.Q3.SoloCap

namespace NDCSGeneral.Q3.DP
open Case4

variable {P : List Nat} {a b p u v : Nat} {m : Case4} {U : Three.Slots}

def pay (m : Case4) (p a b : Nat) (S : List Nat) :=
  amount m p (decide (a ∈ S)) (decide (b ∈ S)) S.length

theorem pay_perm (m : Case4) (p a b : Nat) (X Y : List Nat) (h : X.Perm Y) :
    pay m p a b X = pay m p a b Y := by simp only [pay,h.mem_iff,h.length_eq]

theorem rising (m : Case4) (p j : Nat) (x : Bool) :
    amount m p false x j ≤ amount m p true x j ∧
    amount m p x false j ≤ amount m p x true j := by
  cases m <;> cases x <;> simp [amount,units] <;> omega

theorem priority (nd : P.Nodup) (hu : u ∈ P)
    (d : 2*u-sched u ≤ 2*v-sched v) (j : Bool)
    (other : u ≠ b ∧ v ≠ b ∨ (j=true ∧ (m=rank ∨ m=side)) ∨ (j=false ∧ m=centre)) :
    let F := fun r => if j then pay m p r b else pay m p b r
    mass sched P (F v) ≤ mass sched P (F u) := by
  dsimp only
  by_cases he : u=v
  · subst v; exact Nat.le_refl _
  by_cases hv : v ∈ P
  · apply swap_groups nd hu hv he d
    · cases j <;> exact pay_perm _ _ _ _
    · cases j <;> exact pay_perm _ _ _ _
    intro S nu nv
    have := rising m p S.length (decide (b ∈ S))
    have r := rising m p (S.length+1) (decide (b ∈ S))
    rcases other with ⟨x,y⟩|⟨rfl,rfl|rfl⟩|⟨rfl,rfl⟩
    · cases j <;> simp [pay,nu,nv,he,Ne.symm he,Ne.symm x,Ne.symm y,r.1,r.2]
    all_goals simp [pay,nu,nv,he,Ne.symm he,amount,units] <;> omega
  apply mono
  intro S hs
  have nv : v ∉ S := fun z => hv (hs.subset z)
  have r := rising m p S.length (decide (b ∈ S))
  cases j <;> by_cases nu : u ∈ S <;> simp [pay,nu,nv,r.1,r.2]

theorem priority_cross (nd : P.Nodup) (hu : u ∈ P)
    (d : 2*u-sched u ≤ 2*v-sched v) (p : Nat) :
    mass sched P (pay pair p v u) ≤ mass sched P (pay pair p u v) := by
  by_cases he : u=v
  · subst v; exact Nat.le_refl _
  by_cases hv : v ∈ P
  · apply swap_groups nd hu hv he d (pay_perm _ _ _ _) (pay_perm _ _ _ _)
    intro S nu nv
    simp [pay,nu,nv,he,Ne.symm he,amount,units]
    omega
  apply mono
  intro S hs
  have nv : v ∉ S := fun z => hv (hs.subset z)
  by_cases nu : u ∈ S <;> simp [pay,nu,nv,amount,units] <;> omega

theorem order5 (ha : Leaf a) : 2*5-sched 5 ≤ 2*a-sched a := by
  have h := sched_floor a ha
  change 8 ≤ _
  unfold floorD at h
  split at h <;> (try split at h) <;> (try split at h) <;> omega

theorem order7 (ha : Leaf a) (e : a ≠ 5) : 2*7-sched 7 ≤ 2*a-sched a := by
  have h := sched_floor a ha
  change 12 ≤ _
  unfold floorD at h
  rw [if_neg e] at h
  split at h <;> (try split at h) <;> omega

theorem priority_pair (nd : P.Nodup) (f : 5 ∈ P) (g : 7 ∈ P)
    (ha : Leaf a) (hb : Leaf b) (ab : a ≠ b) (p : Nat) :
    mass sched P (pay pair p a b) ≤ mass sched P (pay pair p 5 7) := by
  have last {r : Nat} (hr : Leaf r) (ne : r ≠ 5) :
      mass sched P (pay pair p 5 r) ≤ mass sched P (pay pair p 5 7) :=
    priority (b := 5) (m := pair) (p := p) nd g (order7 hr ne) false (.inl ⟨by decide,ne⟩)
  by_cases e : b=5
  · subst b; exact Nat.le_trans (priority_cross nd f (order5 ha) p) (last ha ab)
  exact Nat.le_trans (priority (b := b) (m := pair) (p := p) nd f (order5 ha)
    true (.inl ⟨Ne.symm e,ab⟩)) (last hb e)

theorem prime_pay (nd : P.Nodup) (f : 5 ∈ P) (g : 7 ∈ P)
    (h : Situation U m a b) (p : Nat) :
    mass sched P (pay (used m a b p) p a b) ≤ mass sched P (pay (used m a b p) p 5 7) := by
  have x (ha : Leaf a) (m : Case4) (hm : m=rank ∨ m=side) :
      mass sched P (pay m p a b) ≤ mass sched P (pay m p 5 7) := by
    apply Nat.le_trans (priority (m := m) (p := p) (b := b) nd f (order5 ha) true
      (.inr (.inl ⟨rfl,hm⟩)))
    apply mono
    intro S _
    rcases hm with rfl|rfl <;> simp [pay,amount,units]
  by_cases e : p=a
  · apply mono
    intro S _
    simp [used,e,pay]
    split <;> simp [amount,units]
  cases h with
  | centered ha ne _ =>
    simp only [used,if_neg e,reduceCtorEq,false_and,if_false]
    apply Nat.le_trans (priority (m := centre) (p := p) (b := a) nd g (order7 ha ne)
      false (.inr (.inr ⟨rfl,rfl⟩)))
    apply mono
    intro S _
    simp [pay,amount,units]
  | ranked ha _ _ _ _ =>
    simpa only [used,if_neg e,reduceCtorEq,false_and,if_false] using x ha rank (.inl rfl)
  | paired ha hb ab _ _ _ _ =>
    by_cases y : p=b
    · rw [used,if_neg e,if_pos ⟨rfl,y⟩]; exact x ha side (.inr rfl)
    rw [used,if_neg e,if_neg (fun z => y z.2)]
    exact priority_pair nd f g ha hb ab p

end NDCSGeneral.Q3.DP
