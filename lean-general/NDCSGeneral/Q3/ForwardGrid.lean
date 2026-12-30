import NDCSGeneral.Q3.ForwardDummy

namespace NDCSGeneral.Q3.Forward
open Sieve DP Three

variable {q N r : Nat} {s : Family} {b z : Int} {X : Trials}

theorem reordered (cov : Covers s) (good : Good s b z) (lim : Bound s N)
    (perm : X.Perm (primes 5 N)) (τ : Nat → Nat) (v : valid τ X) :
    den τ X ≤ envelope τ (copies [0,1,2,3] (Tagged s b z)) X [] := by
  have nd := perm.nodup_iff.mpr (primes_nodup _ _)
  have pr : ∀ p ∈ X, Atom p := fun p m => (primes_mem.mp (perm.mem_iff.mp m)).2.2
  let L := entries [0,1,2,3] N
  let F (i : Nat × Nat) := Tagged s b z i.1 i.2
  let a (i : Nat × Nat) := tagDigit s b z i.1 i.2
  have g : grid L requires (fun i => residue (a i)) (primes 5 N) F := by
    apply project_grid (d := Prod.snd) (a := a)
    · intro y
      obtain ⟨k,n,hk,hn,hu,hx⟩ := tag_covers cov good lim y
      exact ⟨(k,n),entries_mem.mpr ⟨hk,hn⟩,hu,hx⟩
    rintro ⟨k,n⟩ hi hu
    have hn : Ordinary n := hu.1
    obtain ⟨p,hp,hd⟩ := atom_factor hn.1
    have hle := Nat.le_trans (Nat.le_of_dvd (Nat.lt_trans Nat.zero_lt_one hn.1) hd)
      (entries_mem.mp hi).2
    exact ⟨p,primes_mem.mpr ⟨hle,(hp.leaf hn hd).1,hp⟩,hd⟩
  have g' : grid L requires (fun i => residue (a i)) X F := by
    intro x
    obtain ⟨i,m,f,⟨p,h,d⟩,k⟩ := g x
    exact ⟨i,m,f,⟨p,perm.mem_iff.mpr h,d⟩,fun u t => k u (perm.mem_iff.mp t)⟩
  apply Nat.le_trans (cover_price _ _ _ _ nd v g')
  apply price_envelope τ (by simpa using pr) (by simp) nd
  rintro ⟨k,n⟩ hi hu
  have hn : Ordinary n := hu.1
  refine ⟨hu,hn.2.1,?_⟩
  intro p hp hd
  have le := Nat.le_trans (Nat.le_of_dvd (Nat.lt_trans Nat.zero_lt_one hn.1) hd)
    (entries_mem.mp hi).2
  exact .inr (perm.mem_iff.mpr (primes_mem.mpr ⟨le,(hp.leaf hn hd).1,hp⟩))

def Avoid (q : Nat) (X : Trials) := ∀ p ∈ X, Leaf p ∧ q ≠ p

theorem miss_price {w : Nat → Nat} (hq : Leaf q) (one : ∀ n, ¬q ∣ n → w n ≤ 1)
    (a : Avoid q X) (S : Trials) (g : Avoid q S) :
    envelope front w X S ≤ envelope front (fun _ => 1) X S := by
  have cp (L : Trials) (h : Avoid q L) (p : Nat) (d : ¬q ∣ p) :
      capacity w L p ≤ capacity (fun _ => 1) L p := by
    induction L generalizing p with
    | nil => exact one p d
    | cons x L ih =>
      obtain ⟨hx,e⟩ := h x (by simp)
      specialize ih (fun _ m => h _ (List.mem_cons_of_mem x m))
      exact Nat.add_le_add (ih p d) (ih _ (miss_mul hq hx e d))
  induction X generalizing S with
  | nil => exact Nat.le_refl _
  | cons p X ih =>
    specialize ih (fun _ m => a _ (List.mem_cons_of_mem p m))
    obtain ⟨hp,e⟩ := a p (by simp)
    have u := cp S g p (fun d => e (leaf_eq hq hp d))
    have j : Avoid q (p::S) := by
      intro x m
      rcases List.mem_cons.mp m with rfl|h
      · exact ⟨hp,e⟩
      exact g _ h
    rw [envelope,envelope]
    exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _
      (Nat.sub_le_sub_right (Nat.mul_le_mul_left _ u) _)) (Nat.mul_le_mul_left _ (ih _ j)))
      (Nat.mul_le_mul_left _ (ih _ g))

noncomputable def mass4 (s : Family) (b z : Int) :=
  copies [0,1,2,3] (Tagged s b z)

def Through (s : Family) (b z : Int) (q : Nat) :=
  ∀ n, ¬q ∣ n → mass4 s b z n ≤ 1

theorem four (s : Family) (b z : Int) (n : Nat) : mass4 s b z n ≤ 4 :=
  List.length_filter_le ..

theorem paired (hq : Leaf q) (h : Through s b z q) :
    ∀ n, capacity (mass4 s b z) [q] n ≤ 5 := by
  intro n
  rw [capacity,capacity,capacity]
  by_cases d : q ∣ n
  · have zero : mass4 s b z (n*q) = 0 := by
      unfold mass4 copies count
      rw [List.filter_eq_nil_iff.mpr]
      · rfl
      intro i _
      have none : ¬Tagged s b z i (n*q) := fun g =>
        Nat.ne_of_gt hq.ordinary.1 (g.1.2.1 q (Nat.mul_dvd_mul d (Nat.dvd_refl _)))
      simp [none]
    have := four s b z n
    omega
  exact Nat.add_le_add (h n d) (four s b z (n*q))

end NDCSGeneral.Q3.Forward
