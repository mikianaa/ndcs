import NDCSGeneral.Q3.TwoResult
import NDCSGeneral.Q3.RankCost

namespace NDCSGeneral.Q3.Cells
open DP Sieve Three
variable {s : Family} {b z : Int} {p q k d n : Nat} {D L S : List Nat}

def freeN (D S : List Nat) := (S.filter fun x => decide (x ∉ D)).length

theorem free_cons (D S : List Nat) (p : Nat) :
    freeN D (p::S) = if p ∈ D then freeN D S else freeN D S + 1 := by
  by_cases m : p ∈ D <;> simp [freeN,m]

theorem enough_zero (j : Nat) : enough j 0 = 2^j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [enough,show 0-1=0 by rfl,ih,Nat.pow_succ,Nat.mul_two]

theorem enough_mono {i j : Nat} (e : i ≤ j) (k : Nat) : enough i k ≤ enough j k := by
  induction e with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [enough]; exact Nat.le_trans ih (Nat.le_add_right ..)

theorem trimmed (f : Nat → Nat) (S D : List Nat) (p k : Nat) (cap : ∀ u, f u ≤ 1)
    (low : ∀ L : List Nat, L.Sublist S → L.length < k → f (L.foldl Nat.mul p) = 0)
    (miss : ∀ L : List Nat, L.Sublist S → (∀ r ∈ L, r ∉ D) → f (L.foldl Nat.mul p) = 0) :
    capacity f S p + enough (freeN D S) k ≤ enough S.length k := by
  induction S generalizing p k with
  | nil =>
    have m : f p = 0 := miss [] .slnil (by simp)
    simp [capacity,m,freeN]
  | cons q S ih =>
    have a := ih p k (fun L h l => low L (h.cons q) l) (fun L h => miss L (h.cons q))
    have lo : ∀ L : List Nat, L.Sublist S → L.length < k-1 → f (L.foldl Nat.mul (p*q)) = 0 :=
      fun L h l => low (q::L) (h.cons_cons q) (by simp; omega)
    rw [capacity,List.length_cons,enough,free_cons]
    split
    · have := high_rank f S (p*q) _ cap lo; omega
    next m =>
      have u := ih (p*q) (k-1) lo (fun L h v =>
        miss (q::L) (h.cons_cons q) (by simp [m]; exact v))
      rw [enough]; omega

theorem leaf_fold (hp : Leaf p) (l : ∀ r ∈ L, Leaf r) (h : p ∣ L.foldl Nat.mul d) :
    p ∣ d ∨ p ∈ L := by
  induction L generalizing d with
  | nil => exact .inl h
  | cons q L ih =>
    rcases ih (fun r m => l _ (List.mem_cons_of_mem _ m)) (d := d*q) h with e|m
    · by_cases a : p=q
      · exact .inr (by simp [a])
      exact .inl (Classical.byContradiction (fun n => miss_mul hp (l q (by simp)) a n e))
    exact .inr (List.mem_cons_of_mem _ m)

def Avoid (D : List Nat) (n : Nat) := ∀ r ∈ D, ¬ r ∣ n

structure Rules (s : Family) (b z : Int) (k : Nat) (D : List Nat) (q : Nat) : Prop where
  size : D.length ≤ k
  leaves : ∀ r ∈ D, Leaf r
  high : ¬ Short s b z (k-1)
  zero : ∀ n, Avoid D n → more s b z n = 0 ∧ pool s z n = 2
  only : ∀ p, Usable p → p ≠ q → pool s z p = 2

theorem meet_zero (cl : Clean s) (e : Extra s b z d)
    (h : ∀ r, Leaf r → r ∣ d → ¬r ∣ n) : more s b z n = 0 ∧ pool s z n = 2 := by
  have m : Nat.gcd d n = 1 := Classical.byContradiction (fun ne =>
    (support_meet e.1.1).mp ne |>.elim fun r ⟨a,u,v⟩ => h r a u v)
  have off : ¬Extra s b z n := fun a => bb cl e.1.1 e.2 a.2 m
  have l (b' : Int) (a : Slot s b' z 3 (5*n) ∨ Slot s b' z 6 (5*n)) : False :=
    row_meets cl (b := b') ⟨e.2.1,by intros; omega,e.2.2.2⟩ e.1 a m
  have a : ¬ (s.mem (15*n) ∧ s.a (15*n)%3=z%3) := by
    intro u
    apply l b; left; unfold Slot
    rw [show 3*(5*n)=15*n by omega]
    exact ⟨u.1,fun _ => by omega,fun _ => u.2⟩
  have g : ¬ (s.mem (30*n) ∧ s.a (30*n)%3=z%3) := by
    intro u
    apply l (s.a (30*n)); right; unfold Slot
    rw [show 6*(5*n)=30*n by omega]
    exact ⟨u.1,fun _ => rfl,fun _ => u.2⟩
  simp [more,pool,bit,off,a,g]

theorem pool_off (hp : Usable p) (no : ¬Point s b z p) : pool s z p = 2 := by
  have a : ¬ (s.mem (15*p) ∧ s.a (15*p)%3=z%3) := by
    intro u
    apply no; refine ⟨hp,.inl ?_⟩; unfold Slot
    rw [show 3*(5*p)=15*p by omega]
    exact ⟨u.1,fun _ => by omega,fun _ => u.2⟩
  have g : ¬ (s.mem (30*p) ∧ s.a (30*p)%3=z%3) := by
    intro u
    apply no; refine ⟨hp,.inr ?_⟩; unfold Slot
    rw [show 6*(5*p)=30*p by omega]
    exact ⟨u.1,fun _ => rfl,fun _ => u.2⟩
  simp [pool,bit,a,g]

theorem rules_exist (cl : Clean s) (h : Long s b z) (lo : ¬Short s b z (k-1))
    (e : Short s b z k) : ∃ D q, Rules s b z k D q := by
  obtain ⟨p,L,hp,l,len,x⟩ := e
  have u : ∃ q, ∀ a, Point s b z a → a=q := by
    by_cases m : ∃ q, Point s b z q
    · obtain ⟨q,a⟩ := m
      exact ⟨q,fun i g => h.2.2.2 i q g a⟩
    exact ⟨0,fun i g => False.elim (m ⟨i,g⟩)⟩
  obtain ⟨q,only⟩ := u
  refine ⟨p::L,q,by simp; omega,by simp [hp]; exact l,lo,?_,
    fun a ha n => pool_off ha (fun v => n (only a v))⟩
  intro n avoid
  apply meet_zero cl x
  intro r hr hd
  apply avoid r
  rcases leaf_fold hr l hd with a|a
  · exact List.mem_cons.mpr (.inl (leaf_eq hr hp a))
  exact List.mem_cons_of_mem _ a

end NDCSGeneral.Q3.Cells
