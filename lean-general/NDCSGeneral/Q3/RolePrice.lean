import NDCSGeneral.Q3.RoleScan
import NDCSGeneral.Q3.LastTotal
namespace NDCSGeneral.Q3.Thirteen
open DP Sieve Three Cells
set_option maxHeartbeats 16000000
set_option maxRecDepth 48000
variable {q : Quote} {f g : Nat → Nat} {b : Bill} {z : Nat}

noncomputable def middle := strip 13 16371

theorem middle_eq : beginList = head4 ++ middle := by
  have e : strip 4 9 = head4 := by rw [strip_segment (by decide)]; decide +kernel
  rw [←e,middle,←strip_add]; rfl

theorem late_ok : Late middle := by
  have h : (segment 13 16371).all (fun p => decide (20 ≤ 2*p-schedule p)) = true := by decide +kernel
  intro i m
  refine ⟨(strip_mem.mp m).1,of_decide_eq_true (List.all_eq_true.mp h _ ?_)⟩
  rw [←strip_segment (by decide)]
  exact m

theorem middle_nd : (head4++middle).Nodup := by
  rw [←middle_eq]; exact strip_nd .. 

theorem after (h : Ready q f) (c : Checked q b) :
    weight*mass schedule head4.reverse (bill schedule (price q.k f) middle) ≤
      den schedule head4 * den schedule middle * debit f middle b := by
  obtain ⟨w,e⟩ := c
  rw [←strip_segment (by decide)] at e
  obtain ⟨x,y,d⟩ := List.nodup_append.mp middle_nd
  have a := pay_scan (P := []) ((List.reverse_perm head4).nodup_iff.mpr x)
    (by simp [Late]) h initial y late_ok (fun i m v => d i (List.mem_reverse.mp v) i m rfl)
  simp only [List.nil_append,den_reverse,middle,e] at a
  exact a

def ceilingCost (q : Quote) (b : Bill) (f : Nat → Nat) :=
  b.base + (freq q.ref 1 head4 - freq f 1 head4)*b.add1 +
    (freq q.ref 4 head4 - freq f 4 head4)*b.add4

def TestHead (q : Quote) (b : Bill) (z : Nat) (cut : Bool) :=
  ∀ a ∈ [0,1,4], ∀ i ∈ [0,1,4], ∀ j ∈ [0,1,4], ∀ l ∈ [0,1,4],
    let m := pattern a i j l
    (cut = true → a=0 ∧ i=0) →
    freq m 1 head4 ≤ freq q.ref 1 head4 → freq m 4 head4 ≤ freq q.ref 4 head4 →
    weight * bill schedule (price q.k m) head4 [] + den schedule head4 * ceilingCost q b m ≤
      den schedule head4*z

instance (q : Quote) (b : Bill) (z : Nat) (cut : Bool) : Decidable (TestHead q b z cut) := by
  unfold TestHead; infer_instance

def Priced (F : Nat → Test) (z : Nat) :=
  weight * bill schedule F beginList [] ≤ den schedule beginList*z

theorem checked_price {cut : Bool} (h : Ready q f) (c : Checked q b)
    (a : Budget f (freq q.ref 1 head4) (freq q.ref 4 head4))
    (d : cut = true → f 5=0 ∧ f 7=0) (e : TestHead q b z cut) : Priced (price q.k f) z := by
  let m := pattern (f 5) (f 7) (f 11) (f 13)
  have same (i) (mi : i ∈ head4) : f i = m i := by
    simp only [head4,List.mem_cons,List.not_mem_nil,or_false] at mi
    rcases mi with rfl|rfl|rfl|rfl <;> rfl
  have fe (i) : freq f i head4 = freq m i head4 := by
    rfl
  have hb : bill schedule (price q.k f) head4 [] ≤ bill schedule (price q.k m) head4 [] := by
    apply bill_mono
    intro p mp S sub
    have eq : S.map f = S.map m := List.map_congr_left fun {i} v =>
      same i ((sub i v).resolve_left (by simp))
    rw [price,price,eq,same _ mp]
    exact Nat.le_refl _
  obtain ⟨u,v⟩ := a _ middle_nd
  rw [freq_join,fe] at u v
  have co : debit f middle b ≤ ceilingCost q b m := by
    unfold debit ceilingCost
    exact Nat.add_le_add (Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul_right _ (by omega)))
      (Nat.mul_le_mul_right _ (by omega))
  have mem (p) : f p ∈ [0,1,4] := by simpa using h.color p
  have test := e _ (mem 5) _ (mem 7) _ (mem 11) _ (mem 13) d
    (Nat.le_trans (Nat.le_add_right ..) u) (Nat.le_trans (Nat.le_add_right ..) v)
  have join := bill_join (price q.k f) head4 middle []
  rw [mass,mass,List.append_nil] at join
  rw [Priced,middle_eq,join,den_append]
  exact rank_join (Nat.mul_le_mul_left weight hb) (after h c)
    (Nat.le_trans (Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul_left _ co)) test)

theorem fixed_after (h : Ready q q.ref) (c : Checked q b) (x : b.add1 = 0) (y : b.add4 = 0) :
    weight*mass schedule head4.reverse (bill schedule (price q.k q.ref) middle) ≤
      den schedule head4 * den schedule middle * b.base := by
  simpa only [debit,x,y,Nat.mul_zero,Nat.add_zero] using after h c

end NDCSGeneral.Q3.Thirteen
