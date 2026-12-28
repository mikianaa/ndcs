import NDCSGeneral.Q3.RoleCapacity
namespace NDCSGeneral.Q3.Thirteen
open DP Sieve Three Cells Forward Twelve
set_option maxHeartbeats 3000000
variable {q : Quote} {b : Bill} {U : ListAt} {p a i z : Nat} {A B : Trials}

def paint (A B : Trials) (i : Nat) := if i ∈ B then 4 else if i ∈ A then 1 else 0
theorem paint_color (A B : Trials) : Color (paint A B) := by
  intro i; unfold paint; repeat' split
  all_goals decide

theorem paint_budget (A B : Trials) : Budget (paint A B) A.length B.length := by
  intro L nd
  constructor
  · apply slot_length (List.filter_sublist.nodup nd)
    intro i m
    have h := of_decide_eq_true (List.mem_filter.mp m).2
    unfold paint at h
    split at h
    · contradiction
    split at h
    · assumption
    contradiction
  apply slot_length (List.filter_sublist.nodup nd)
  intro i m
  have h := of_decide_eq_true (List.mem_filter.mp m).2
  unfold paint at h
  split at h
  · assumption
  split at h <;> contradiction

theorem paint_lo (h : a ∈ A) (B : Trials) : 1 ≤ paint A B a := by
  unfold paint; rw [if_pos h]; split <;> decide

theorem paint_hi (h : a ∈ B) (A : Trials) : 4 ≤ paint A B a := by simp [paint,h]

def singleLimit := 936115 * 10^30
def largeLimit := 625155 * 10^30

theorem paint_price (c : Checked q b) (ranked : Ranked q head4)
    (test : TestHead q b z false)
    (x : A.length = freq q.ref 1 head4) (y : B.length = freq q.ref 4 head4)
    (cap : (0 < B.length → 4 ≤ q.top) ∧ (0 < A.length → 1 ≤ q.top)) :
    Priced (price q.k (paint A B)) z := by
  have u := paint_budget A B
  rw [x,y] at u
  apply checked_price _ c u (fun t => by contradiction) test
  refine ⟨paint_color _ _,ranked.1,?_,prefer (paint_color _ _) ranked u (by decide)
    (fun _ m => m) (fun _ m n => (n m).elim)⟩
  intro i _
  unfold paint
  split
  · next m => exact cap.1 (List.length_pos_of_mem m)
  split
  · next m => exact cap.2 (List.length_pos_of_mem m)
  exact Nat.zero_le _

theorem large_ready (h : 11 ≤ p) : Ready largeQ (paint [p] []) := by
  refine ⟨paint_color _ _,ranked11.1,?_,prefer (paint_color _ _) ranked11 (paint_budget [p] [])
    (by decide) (by decide) ?_⟩
  · intro i _; simp [paint,largeQ]; split <;> decide
  intro i m n
  simp [head4] at m
  simp at n
  simp [paint,show i ≠ p by omega]

end NDCSGeneral.Q3.Thirteen
