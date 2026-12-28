import NDCSGeneral.Q3.ExtraTotals
import NDCSGeneral.Q3.LongResult

namespace NDCSGeneral.Q3.Grid
open DP Sieve Three Cells
variable {D : Trials} {w f : Nat → Nat} {s : Family} {b z : Int} {r m : Nat}

def shift (w : Nat → Nat) (n : Nat) := w (n*7)

def HasMarks (w : Nat → Nat) :=
  ∃ D, D.Nodup ∧ (∀ p ∈ D, Usable p) ∧ D.length=3 ∧ Forces w D

theorem marks (cl : Clean s) (h : Wide.Triple s b z) : HasMarks (more s b z) := by
  obtain ⟨a,c,d,nd,u,v,t⟩ := h
  refine ⟨[a,c,d],nd,by simp [u.1,v.1,t.1],rfl,?_⟩
  intro n e p mp
  have l : Extra s b z n := Classical.byContradiction (fun h => e (if_neg h))
  simp at mp
  rcases mp with rfl|rfl|rfl
  · exact point_rule cl u l
  · exact point_rule cl v l
  exact point_rule cl t l

theorem shift_forces (pr : ∀ q ∈ D, Prime q) (h : Forces w D) : Forces (shift w) D := by
  intro n e q m
  have l := pr q m
  exact Classical.byContradiction fun o => miss_mul l.1 leaf_seven (Nat.ne_of_gt l.2) o
    (h (n*7) e q m)

theorem add_forces (pr : ∀ q ∈ D, Prime q) (h : Forces w D) : Forces (bundle w) D := by
  intro n e q m
  by_cases a : w n = 0
  · exact shift_forces pr h n (by simpa [shift,bundle,a] using e) q m
  exact h n a q m

theorem increase_bound {u : Kind} (h : ∀ n, f n ≤ u.base) (w : Nat → Nat) (X : Trials) :
    envelope plan (fun i => f i+w i) X [] ≤
      envelope plan f X [] + bill plan (increase u w) X [] := by
  rw [as_bill,as_bill,←bill_add]
  apply bill_mono
  intro p _ S _
  rw [cap_add]
  have t := delta_mono (t := plan p) (capacity_limit h S p) (Nat.le_refl (capacity w S p))
  unfold increase delta at *
  omega

theorem avoid_seven (h : ∀ n, w n ≠ 0 → 7 ∣ n) (S : Trials) (pr : ∀ q ∈ S, Prime q)
    (n : Nat) (miss : ¬7 ∣ n) : capacity w S n = 0 := by
  induction S generalizing n with
  | nil => exact Classical.byContradiction (fun e => miss (h n e))
  | cons q S ih =>
    have a := pr q (by simp)
    specialize ih (fun i m => pr i (List.mem_cons_of_mem _ m))
    rw [capacity,ih _ miss,ih _ (miss_mul leaf_seven a.1 (Nat.ne_of_lt a.2) miss)]

theorem cannot_add (h : ∀ n, w n ≠ 0 → 7 ∣ n) (m : Nat) (f : Nat → Nat) :
    envelope plan (fun i => f i+w i) (span m) [] ≤ envelope plan f (span m) [] := by
  rw [as_bill,as_bill]
  apply bill_mono
  intro p hp S hs
  have pr (q : Nat) (l : q ∈ span m) : Prime q :=
    ⟨(usable_strip (a:=7) (by decide) l).1,(strip_mem.mp l).1⟩
  have a := pr _ hp
  have ne : ¬7 ∣ p := fun d => Nat.ne_of_lt a.2 (leaf_eq leaf_seven a.1 d)
  rw [cap_add,avoid_seven h S (fun q m => pr q ((hs q m).resolve_left (by simp))) p ne,Nat.add_zero]
  exact Nat.le_refl _

noncomputable def CostAt (r : Nat) (w : Nat → Nat) (m : Nat) :=
  envelope plan (bundle w) (span m) [] + (r-1)*envelope plan w (span m) []

theorem fee_extra (h : HasMarks w) (cap : ∀ n, w n ≤ 1) (hf : ∀ n, f n ≤ 5) (hr : r ≤ 7)
    (m : Nat) :
    weight*CostAt r (fun i => f i+w i) m ≤
      weight*CostAt r f m + den plan (span m)*rent := by
  obtain ⟨D,nd,us,len,req⟩ := h
  have bd : ∀ n, bundle f n ≤ 10 := fun n => Nat.add_le_add (hf n) (hf _)
  have eq : bundle (fun i => f i+w i) = fun i => bundle f i+bundle w i := by
    funext i; simp only [bundle]; omega
  unfold CostAt
  rw [eq]
  by_cases a : 7 ∈ D
  · have seven (n) (e : w n ≠ 0) : 7 ∣ n := req _ e 7 a
    have sub : D.erase 7 ⊆ D := fun i m => List.mem_of_mem_erase m
    have pr : ∀ i ∈ D.erase 7, Prime i := by
      intro i l
      have e := us i (sub l)
      have g : i ≠ 7 := by rintro rfl; exact nd.not_mem_erase l
      exact ⟨e.1,by have := e.2; omega⟩
    have ok : Supported yes7 (D.erase 7) (shift w) := by
      refine ⟨nd.erase _,pr,?_,shift_forces pr (fun n l i y => req n l i (sub y)),fun n => cap _⟩
      rw [List.length_erase_of_mem a,len]; rfl
    have e := yes_total ok m
    have t := cannot_add seven m (fun i => bundle f i+shift w i)
    have q : (fun i => bundle f i+bundle w i) = fun i => (bundle f i+shift w i)+w i := by
      funext i; unfold bundle shift; omega
    rw [q]
    apply Nat.le_trans (Nat.mul_le_mul_left weight (Nat.add_le_add (Nat.le_trans t (increase_bound
      (u := yes7) bd (shift w) _)) (Nat.mul_le_mul_left _ (cannot_add seven m f))))
    rw [Nat.mul_add,Nat.mul_add]
    rw [Nat.mul_add weight (envelope ..) ((r-1)*_)]
    omega
  have pr : ∀ i ∈ D, Prime i := by
    intro i l
    have e := us i l
    have g : i ≠ 7 := by rintro rfl; contradiction
    exact ⟨e.1,by have := e.2; omega⟩
  have small : Supported no7 D w := ⟨nd,pr,len,req,cap⟩
  have big : Supported both7 D (bundle w) :=
    ⟨nd,pr,len,add_forces pr req,fun n => Nat.add_le_add (cap n) (cap _)⟩
  have e := both_total big m
  have t := plain_total small m
  apply Nat.le_trans (Nat.mul_le_mul_left weight (Nat.add_le_add
    (increase_bound (u := both7) bd (bundle w) _) (Nat.mul_le_mul_left _ (increase_bound (u := no7) hf w _))))
  have g := Nat.mul_le_mul (show r-1 ≤ 6 by omega) t
  rw [Nat.mul_left_comm (r-1) weight] at g
  simp only [Nat.mul_add]
  unfold rent
  omega

end NDCSGeneral.Q3.Grid
