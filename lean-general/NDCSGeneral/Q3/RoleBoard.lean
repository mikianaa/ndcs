import NDCSGeneral.Q3.RoleSort
namespace NDCSGeneral.Q3.Thirteen
open DP Sieve Three Cells
set_option maxHeartbeats 3000000
variable {q : Quote} {f g : Nat → Nat} {P S X : Trials} {i a b : Nat}

def freq (f : Nat → Nat) (i : Nat) (S : Trials) :=
  (S.filter fun x => decide (f x = i)).length
theorem freq_step (f : Nat → Nat) (i a : Nat) (S : Trials) :
    freq f i (a::S) = (if f a = i then 1 else 0) + freq f i S := by
  by_cases e : f a = i <;> simp [freq,e,Nat.add_comm]

theorem freq_join (f : Nat → Nat) (i : Nat) (S T : Trials) :
    freq f i (S++T) = freq f i S + freq f i T := by simp [freq]

def Color (f : Nat → Nat) := ∀ i, f i = 0 ∨ f i = 1 ∨ f i = 4

def Budget (f : Nat → Nat) (a b : Nat) := ∀ L : Trials, L.Nodup →
  freq f 1 L ≤ a ∧ freq f 4 L ≤ b

theorem num_freq (h : Color f) (S : Trials) (r : Nat) (hr : 0 < r) :
    num f r S = (if r ≤ 1 then freq f 1 S else 0) + (if r ≤ 4 then freq f 4 S else 0) := by
  induction S with
  | nil => simp [num,freq]
  | cons p S ih =>
    rw [num_step,ih,freq_step,freq_step]
    rcases h p with z|z|z <;> rw [z] <;> split <;> split <;> simp <;> omega

def Late (P : Trials) := ∀ i ∈ P, 13 < i ∧ 20 ≤ 2*i-schedule i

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

theorem room_of_budget (h : Color f) (j : Color g)
    (r : Budget f (freq g 1 S) (freq g 4 S)) (nd : (S++P).Nodup) :
    Room f g (S++P) := by
  intro l hl
  obtain ⟨x,y⟩ := r _ nd
  rw [num_freq h _ _ hl,num_freq j _ _ hl,freq_join g,freq_join g]
  split <;> split <;> omega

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


theorem pattern_zero (a b c d : Nat) : ∀ p, 13 < p → pattern a b c d p = 0 := by
  intro p h
  unfold pattern
  repeat' split
  all_goals omega

theorem fixed_ready (h : Color q.ref) (z : ∀ p, 13 < p → q.ref p = 0) : Ready q q.ref :=
  ⟨h,z,fun i m => by rw [z i m]; exact Nat.zero_le _,fun _ _ _ _ _ => Nat.le_refl _⟩

theorem pattern_color (a b c d : Nat) (h : ∀ n ∈ [a,b,c,d], n = 0 ∨ n = 1 ∨ n = 4) :
    Color (pattern a b c d) := by
  intro i
  unfold pattern
  repeat' split
  all_goals first | exact .inl rfl | apply h; simp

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

theorem ranked11 : Ranked largeQ [11,13] := by
  refine ⟨pattern_zero 0 0 1 0,pattern_color 0 0 1 0 (by simp),?_⟩
  intro P hp
  change Sorted _ (11::13::P)
  refine .add ?_ ?_ (.add ?_ ?_ (.done fun i m => pattern_zero 0 0 1 0 _ (hp i m).1))
  · intro i m
    rcases List.mem_cons.mp m with rfl|m
    · decide
    exact Nat.le_trans (by decide) (hp i m).2
  · intro i m
    rcases List.mem_cons.mp m with rfl|m
    · decide
    change pattern 0 0 1 0 i ≤ 1
    rw [pattern_zero _ _ _ _ _ (hp i m).1]; decide
  · exact fun i m => (hp i m).2
  intro i m
  exact Nat.le_of_eq (pattern_zero 0 0 1 0 i (hp i m).1)

end NDCSGeneral.Q3.Thirteen
