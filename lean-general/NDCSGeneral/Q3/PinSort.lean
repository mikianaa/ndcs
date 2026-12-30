import NDCSGeneral.Q3.PinLaw
import NDCSGeneral.Q3.RoleBoard

namespace NDCSGeneral.Q3.Thirteen
open DP Sieve Three Cells
set_option maxHeartbeats 16000000
set_option maxRecDepth 48000

namespace Pin
open DP Sieve Three Cells
set_option maxHeartbeats 4000000
variable {k : Kind} {a b r t y : Nat} {f g : Nat → Nat} {P S L : Trials}

theorem pass_le (le : ∀ i ∈ S, f i ≤ g i) :
    pass k t y f S ≤ pass k t y g S := by
  have go (k : Scheme) (d u : Nat) : tally k 0 (S.map f) d u ≤ tally k 0 (S.map g) d u := by
    induction S generalizing d u with
    | nil => exact Nat.le_refl _
    | cons p S ih =>
      specialize ih (fun i h => le i (List.mem_cons_of_mem _ h))
      simp only [List.map_cons,tally]
      exact Nat.add_le_add (ih ..) (Nat.le_trans (ih ..)
        (tally_mono (Nat.add_le_add_left (le p (by simp)) u)))
  have := go k.left 0 y
  have := go k.right 0 y
  simp only [pass,amount,List.length_map]; omega

theorem shift (ord : Sorted g L) (nd : P.Nodup) (nl : L.Nodup) (sub : L ⊆ P)
    (room : Room f g L) (fixed : ∀ i ∈ P, i ∉ L → f i ≤ g i) :
    mass schedule P (pass k t y f) ≤ mass schedule P (pass k t y g) := by
  induction ord generalizing f with
  | @done L z =>
    apply mono
    intro S h
    apply pass_le
    intro i m
    by_cases v : i ∈ L
    · have r := room 1 (by decide)
      rw [num_zero (f := g) (fun i mi => by rw [z i mi]; decide)] at r
      exact Nat.le_trans (show f i ≤ 0 from Nat.le_of_not_gt (fun e => Nat.not_lt_of_ge r (num_pos v e))) (Nat.zero_le _)
    exact fixed i (h.subset m) v
  | @add a L d m s ih =>
    obtain ⟨b,h,u⟩ := maximum f a L
    let w := flipAt f a b
    have wa : w a = f b := by simp [w,flipAt]
    have le : f b ≤ g a := by
      apply Nat.le_of_not_gt
      intro e
      have fz : num g (f b) (a::L) = 0 := by
        apply num_zero
        intro i mi
        rcases List.mem_cons.mp mi with rfl|v
        · exact e
        exact Nat.lt_of_le_of_lt (m _ v) e
      exact Nat.not_lt_of_ge (room (f b) (by omega)) (fz.symm ▸ num_pos h (Nat.le_refl _))
    have wb : w b = f a := by by_cases e : b=a <;> simp [w,flipAt,e]
    have hd : 2*a-schedule a ≤ 2*b-schedule b := by
      rcases List.mem_cons.mp h with rfl|h
      · exact Nat.le_refl _
      exact d _ h
    apply Nat.le_trans (better nd (sub (by simp : a ∈ a::L)) (sub h) hd (u a (by simp))
      wa wb (by intros; simp_all only [w,flipAt,↓reduceIte]) k t y)
    apply ih (List.nodup_cons.mp nl).2 (List.cons_subset.mp sub).2
    · intro r hr
      by_cases e : r ≤ f b
      · have rle := room r hr
        rw [←num_flip nl (by simp : a ∈ a::L) h,num_step,num_step g] at rle
        rw [show flipAt f a b a = f b from wa,if_pos e,if_pos (Nat.le_trans e le)] at rle
        exact Nat.le_of_add_le_add_left rle
      rw [num_zero (f := w) (r := r) (S := L) (by
        intro i mi
        have := u i (List.mem_cons_of_mem _ mi)
        have := u a (by simp)
        unfold w flipAt; split <;> first | omega | split <;> omega)]
      exact Nat.zero_le _
    intro i mi ni
    by_cases e : i=a
    · subst i; exact wa.symm ▸ le
    have v : i ≠ b := by rintro rfl; simp_all
    simpa [w,flipAt,e,v] using fixed i mi (by simp [ni,e])

variable {q : Quote}

def Prefer (q : Quote) (f : Nat → Nat) :=
  ∀ P, (P++head4.reverse).Nodup → Late P → ∀ t y,
    mass schedule (P++head4.reverse) (pass q.k t y f) ≤
      mass schedule (P++head4.reverse) (pass q.k t y q.ref)

structure Ready (q : Quote) (f : Nat → Nat) : Prop where
  color : Color f
  zero : ∀ p, 13 < p → q.ref p = 0
  upper : ∀ p, 13 < p → f p ≤ q.top
  prefer : Prefer q f

def Ranked (q : Quote) (B : Trials) :=
  (∀ p, 13 < p → q.ref p = 0) ∧ Color q.ref ∧
  (∀ P, Late P → Sorted q.ref (B++P))

theorem prefer (h : Color f) (a : Ranked q S) (b : Budget f (freq q.ref 1 S) (freq q.ref 4 S))
    (ns : S.Nodup) (sub : S ⊆ head4) (fix : ∀ i ∈ head4, i ∉ S → f i = 0) : Prefer q f := by
  intro P nd l t y
  have e : (P++head4.reverse).Perm (head4++P) :=
    List.perm_append_comm.trans ((List.reverse_perm head4).append_right P)
  have v : S++P ⊆ P++head4.reverse := by
    intro i m
    apply e.mem_iff.mpr
    exact List.mem_append.mpr ((List.mem_append.mp m).imp (fun a => sub a) id)
  have ns' : (S++P).Nodup := List.nodup_append.mpr ⟨ns,(List.nodup_append.mp nd).1,
    fun i mi j mj eq => (List.nodup_append.mp (e.nodup_iff.mp nd)).2.2 _ (sub mi) j mj eq⟩
  apply shift (a.2.2 P l) nd ns' v (room_of_budget h a.2.1 b ns')
  intro i m n
  have u := (List.mem_append.mp (e.mem_iff.mp m)).resolve_right
    (fun d => n (List.mem_append_right _ d))
  rw [fix _ u (fun d => n (List.mem_append_left _ d))]
  exact Nat.zero_le _


theorem ranked4 {a b c d : Nat} (e : q.ref = pattern a b c d)
    (h : ∀ n ∈ [a,b,c,d], n = 0 ∨ n = 1 ∨ n = 4)
    (l : d ≤ c ∧ c ≤ b ∧ b ≤ a) : Ranked q head4 := by
  refine ⟨e.symm ▸ pattern_zero a b c d,e.symm ▸ pattern_color a b c d h,?_⟩
  intro P hp
  rw [e]
  have low : Sorted (pattern a b c d) P := .done fun i m => pattern_zero _ _ _ _ _ (hp i m).1
  have d5 : 2*5-schedule 5=8 := by decide
  have d7 : 2*7-schedule 7=12 := by decide
  have d11 : 2*11-schedule 11=16 := by decide
  have d13 : 2*13-schedule 13=20 := by decide
  have ge (i) (m : i ∈ P) := (hp i m).2
  have z (i) (m : i ∈ P) := pattern_zero a b c d i (hp i m).1
  change Sorted _ (5::7::11::13::P)
  refine .add ?_ ?_ (.add ?_ ?_ (.add ?_ ?_ (.add ?_ ?_ low)))
  all_goals
    intro i m
    try simp only [List.mem_cons] at m
    have p5 : pattern a b c d 5 = a := rfl
    have p7 : pattern a b c d 7 = b := rfl
    have p11 : pattern a b c d 11 = c := rfl
    have p13 : pattern a b c d 13 = d := rfl
    clear e h hp low
    grind

theorem ranked7 {a b c : Nat} (e : q.ref = pattern 0 a b c)
    (h : ∀ n ∈ [0,a,b,c], n = 0 ∨ n = 1 ∨ n = 4)
    (l : c ≤ b ∧ b ≤ a) : Ranked q [7,11,13] := by
  refine ⟨e.symm ▸ pattern_zero 0 a b c,e.symm ▸ pattern_color 0 a b c h,?_⟩
  intro P hp
  rw [e]
  have low : Sorted (pattern 0 a b c) P := .done fun i m => pattern_zero _ _ _ _ _ (hp i m).1
  have d7 : 2*7-schedule 7=12 := by decide
  have d11 : 2*11-schedule 11=16 := by decide
  have d13 : 2*13-schedule 13=20 := by decide
  have ge (i) (m : i ∈ P) := (hp i m).2
  have z (i) (m : i ∈ P) := pattern_zero 0 a b c i (hp i m).1
  change Sorted _ (7::11::13::P)
  refine .add ?_ ?_ (.add ?_ ?_ (.add ?_ ?_ low))
  all_goals
    intro i m
    try simp only [List.mem_cons] at m
    have p7 : pattern 0 a b c 7 = a := rfl
    have p11 : pattern 0 a b c 11 = b := rfl
    have p13 : pattern 0 a b c 13 = c := rfl
    clear e h hp low
    grind

end Pin

end NDCSGeneral.Q3.Thirteen
