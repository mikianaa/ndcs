import NDCSGeneral.Q3.RoleLaw

namespace NDCSGeneral.Q3.Thirteen
open DP Sieve Three Cells
set_option maxHeartbeats 4000000
variable {k : Scheme} {a b r t y : Nat} {f g : Nat → Nat} {P S L : Trials}

def num (f : Nat → Nat) (r : Nat) (S : Trials) :=
  (S.filter fun i => decide (r ≤ f i)).length

def Room (f g : Nat → Nat) (S : Trials) :=
  ∀ r, 0 < r → num f r S ≤ num g r S

theorem num_step (f : Nat → Nat) (r a : Nat) (S : Trials) :
    num f r (a::S) = (if r ≤ f a then 1 else 0) + num f r S := by
  by_cases m : r ≤ f a <;> simp [num,m,Nat.add_comm]

theorem num_zero (h : ∀ i ∈ S, f i < r) : num f r S = 0 := by
  rw [num,List.filter_eq_nil_iff.mpr (by simpa using h)]
  rfl

theorem num_pos (h : a ∈ S) (l : r ≤ f a) : 0 < num f r S := by
  exact List.length_pos_of_mem (List.mem_filter.mpr ⟨h,decide_eq_true l⟩)

def flipAt (f : Nat → Nat) (a b i : Nat) :=
  if i=a then f b else if i=b then f a else f i

theorem num_flip (nd : S.Nodup) (ha : a ∈ S) (hb : b ∈ S) :
    num (flipAt f a b) r S = num f r S := by
  by_cases h : a=b
  · subst b
    have e : flipAt f a a = f := by funext i; simp [flipAt]; split <;> grind
    rw [e]
  have v := (List.perm_cons_erase ha).trans
    ((List.perm_cons_erase ((List.mem_erase_of_ne (Ne.symm h)).mpr hb)).cons a)
  have eq (g : Nat → Nat) : num g r S = num g r (a::b::(S.erase a).erase b) :=
    (v.filter _).length_eq
  rw [eq,eq f,num_step,num_step,num_step,num_step]
  have same : num (flipAt f a b) r ((S.erase a).erase b) = num f r ((S.erase a).erase b) := by
    unfold num
    congr 1
    apply List.filter_congr
    intro i mi
    have x : i ≠ a := by rintro rfl; exact nd.not_mem_erase (List.mem_of_mem_erase mi)
    have z : i ≠ b := by rintro rfl; exact (nd.erase a).not_mem_erase mi
    simp [flipAt,x,z]
  rw [same]
  simp [flipAt,Ne.symm h]
  omega

theorem pass_le (le : ∀ i ∈ S, f i ≤ g i) :
    pass k t y f S ≤ pass k t y g S := by
  have go (d u : Nat) : tally k 0 (S.map f) d u ≤ tally k 0 (S.map g) d u := by
    induction S generalizing d u with
    | nil => exact Nat.le_refl _
    | cons p S ih =>
      specialize ih (fun i h => le i (List.mem_cons_of_mem _ h))
      simp only [List.map_cons,tally]
      exact Nat.add_le_add (ih ..) (Nat.le_trans (ih ..)
        (tally_mono (Nat.add_le_add_left (le p (by simp)) u)))
  have := go 0 y
  simp only [pass,amount,List.length_map]; omega

inductive Sorted (g : Nat → Nat) : Trials → Prop where
  | done {L : Trials} (z : ∀ i ∈ L, g i = 0) : Sorted g L
  | add {a : Nat} {L : Trials} (d : ∀ i ∈ L, 2*a-schedule a ≤ 2*i-schedule i)
      (m : ∀ i ∈ L, g i ≤ g a) (s : Sorted g L) : Sorted g (a::L)

theorem maximum (f : Nat → Nat) (a : Nat) (L : Trials) :
    ∃ b ∈ a::L, ∀ i ∈ a::L, f i ≤ f b := by
  induction L with
  | nil => exact ⟨a,by simp,by simp⟩
  | cons c L ih =>
    obtain ⟨b,h,m⟩ := ih
    rcases Nat.le_total (f c) (f b) with z|z
    · exact ⟨b,by simp_all only [List.mem_cons]; grind,by simp_all only [List.mem_cons]; grind⟩
    exact ⟨c,by simp,by simp_all only [List.mem_cons]; grind⟩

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

end NDCSGeneral.Q3.Thirteen
