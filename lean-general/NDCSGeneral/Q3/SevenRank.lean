import NDCSGeneral.Q3.SevenHits
namespace NDCSGeneral.Q3.Eleven
open DP Sieve Three Forward Nine Ten
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000

theorem mark_distinct : ∀ a b c d e f : Bool, (withMarks a b c d e f).Nodup := by
  decide +kernel

theorem sub_count {L M : Trials} (nd : L.Nodup) (h : L ⊆ M) :
    L.length ≤ M.length ∧ (M.length ≤ L.length → L.Perm M) := by
  induction L generalizing M with
  | nil =>
    refine ⟨Nat.zero_le _,fun l => ?_⟩
    cases M with
    | nil => exact .nil
    | cons => simp at l
  | cons x L ih =>
    have m := h (List.mem_cons_self ..)
    have e := List.perm_cons_erase m
    rw [List.nodup_cons] at nd
    have t : L ⊆ M.erase x := by
      intro y n
      have ne : y ≠ x := by rintro rfl; exact nd.1 n
      exact (List.mem_erase_of_ne ne).mpr (h (List.mem_cons_of_mem _ n))
    have a := e.length_eq
    rw [List.length_cons] at a ⊢
    obtain ⟨b,c⟩ := ih nd.2 t
    exact ⟨by omega,fun l => ((c (by omega)).cons x).trans e.symm⟩

def triple7 (M : Trials) :=
  ∃ q ∈ [11,13,17,19,23], ∃ p, 29 ≤ p ∧ [5,q,p].Perm M

theorem rank_restriction {M : Trials} (a : atomsOnly M) (ne : 7 ∉ M)
    (h : strong M) : 4 ≤ M.length ∨ triple7 M := by
  by_cases hi : 4 ≤ M.length
  · exact .inl hi
  have nd : (frontMarks M).Nodup := mark_distinct ..
  have sm : frontMarks M ⊆ M := fun _ m => (front_mem.mp m).2
  have l := (sub_count nd sm).1
  have t : ∃ p ∈ M, p ∉ earlyPrimes := by
    apply Classical.byContradiction
    intro no
    exact hi (Nat.le_trans (h.2 (fun p m => Classical.byContradiction (fun w => no ⟨p,m,w⟩))) l)
  obtain ⟨p,m,v⟩ := t
  have big : 29 ≤ p := by
    have hp := a p m
    have o := hp.ordinary
    have n : p ≠ 7 := by rintro rfl; contradiction
    have d : p ≠ 25 := by
      intro z; subst p
      have := hp.2 5 (by decide)
      omega
    have := hp.1
    simp [earlyPrimes] at v
    have := o.2.2.1; have := o.2.2.2
    omega
  have short : (frontMarks M).length ≤ 2 := by
    have k : p ∉ frontMarks M := fun e => v (front_mem.mp e).1
    have i := (sub_count (List.nodup_cons.mpr ⟨k,nd⟩) (M := M)
      (by intro j y; exact (List.mem_cons.mp y).elim (by rintro rfl; exact m) (fun u => sm u))).1
    rw [List.length_cons] at i
    omega
  have five : 5 ∈ frontMarks M := Classical.byContradiction fun no => h.1 (.inr ⟨short,no⟩)
  have q : ∃ q ∈ frontMarks M, q ≠ 5 := by
    apply Classical.byContradiction; intro absent
    apply h.1; left
    exact (sub_count nd (M := [5]) (fun {x} u => List.mem_singleton.mpr
      (Classical.byContradiction (fun e => absent ⟨x,u,e⟩)))).1
  obtain ⟨q,k,neq⟩ := q
  have y := (List.mem_cons.mp (front_mem.mp k).1).resolve_left neq
  right
  refine ⟨q,y,p,big,?_⟩
  have nd' : [5,q,p].Nodup := by simp at y; simp; omega
  apply (sub_count nd' (M := M) ?_).2 (by simp; omega)
  intro i j; simp at j
  rcases j with rfl|rfl|rfl
  · exact sm five
  · exact sm k
  exact m

def SevenBarrier (s : Family) (b : Int) :=
  (∀ M, atomsOnly M → meets s b M → strong M) ∧
    ∀ r n, Ordinary n → Slot s b r 6 n → ¬7 ∣ n →
      strong (support n) ∧ (4 ≤ (support n).length ∨ triple7 (support n))

theorem barrier {s : Family} {b : Int} (loc : LocalData s b) (pair : Pair s b 7)
    (cov : Covers s) : SevenBarrier s b := by
  refine ⟨fun _ => forced_hits loc pair cov,?_⟩
  intro r n o c d
  have a : atomsOnly (support n) := fun _ m => (supported.mp m).2.1
  have h := forced_hits loc pair cov a (meets_cross loc.clean o c d)
  exact ⟨h,rank_restriction a (fun m => d (supported.mp m).2.2) h⟩

end NDCSGeneral.Q3.Eleven
