import NDCSGeneral.Q3.AfterPerm

namespace NDCSGeneral.Q3.After
open Grid Twenty Pure DP Sieve Three Cells
set_option maxHeartbeats 1800000

def Late (F : Choice) := ∀ n, 13 < n → n ≠ 77 → F n ∈ options false

def Loose (r u v x : Vec) :=
  ∃ F G M, Late F ∧ Late G ∧ allocate F G 11 = u ∧
    allocate F G 77 = v ∧ allocate F G 13 = x ∧ AllNeed r F G M

variable {F G : Choice} {r u v w x : Vec} {τ : Schedules}

theorem loose_rotate {σ : Vec → Vec} (m : σ ∈ rotations) (h : Loose r u v x) :
    Loose (σ r) (σ u) (σ v) (σ x) := by
  obtain ⟨F,G,M,hf,hg,rfl,rfl,rfl,h⟩ := h
  have opt : ∀ z ∈ options false, σ z ∈ options false := by
    simp only [rotations,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  refine ⟨fun n => σ (F n),fun n => σ (G n),M,
    fun n l a => opt _ (hf n l a),fun n l a => opt _ (hg n l a),?_⟩
  obtain ⟨a,b,c,d⟩ := h
  simp only [rotations,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨rfl,rfl,rfl,a,b,c,d⟩
  · exact ⟨rfl,rfl,rfl,a,b,d,c⟩
  · exact ⟨rfl,rfl,rfl,b,a,c,d⟩
  · exact ⟨rfl,rfl,rfl,b,a,d,c⟩
  · exact ⟨rfl,rfl,rfl,c,d,a,b⟩
  · exact ⟨rfl,rfl,rfl,c,d,b,a⟩
  · exact ⟨rfl,rfl,rfl,d,c,a,b⟩
  · exact ⟨rfl,rfl,rfl,d,c,b,a⟩


theorem first_menu (hf : Late F) (hg : Late G) (r w : Vec) (τ : Schedules) :
    vs w (fun e => onePivot (τ e) (localScore r F G τ e) 13 []) ≤
      subsets [] (fun T R => menu r (allocate F G 11) (allocate F G 77) w τ 13 T R (allocate F G 13)) := by
  let X := allocate F G 13
  have m (J : Choice) (h : Late J) :=
    menu_le (r := r) (u := allocate F G 11) (v := allocate F G 77) (w := w) (τ := τ)
      (p := 13) (T := []) (R := []) (a := X) (x := X) (by simp)
      (h (13*7) (by decide) (by decide)) (h (13*11) (by decide) (by decide)) (h (13*77) (by decide) (by decide))
  have l := Nat.le_trans (joint_mid r _ _ w τ 13 [] [] X _ _ _ X _ _ _)
    (Nat.add_le_add (m F hf) (m G hg))
  rw [mid_self,←Nat.two_mul] at l
  have b := Nat.le_of_mul_le_mul_left l (by decide)
  have he (k a : Nat) : Grid.hinge (10*2^k) a = fun x => 10*(2^k*x)-a := by
    funext x; simp only [Grid.hinge,Nat.mul_assoc]
  simpa only [jointEntry,entry,vs,localScore,score,midway,X,allocate,mid,he,Nat.mul_assoc,
    onePivot,subsets,factors,Nat.one_mul] using b

theorem initial_bound {M n : Nat} {Y : Trials} (hf : Late F) (hg : Late G)
    (h : AllAdaptive r F G M) (l : M ≤ 11+n) (t : ∀ e ∈ coords, legal (τ e) (strip 11 n))
    (eq : [13]++Y = strip 11 n) (w : Vec) :
    target r (allocate F G 11) (allocate F G 77) (weightAt w τ (strip 11 n)) ≤
      combined r w F G τ Y [13] [] := by
  have b : vs w (fun e => prefix10 (τ e) (localScore r F G τ e) Y [13] []) ≤
      combined r w F G τ Y [13] [] := by
    simp only [prefix10,vs_add,weight_law,combined]
    exact Nat.add_le_add (first_menu hf hg _ _ _) (Nat.le_refl _)
  apply Nat.le_trans _ b
  rw [target,←weight_law]
  apply vs_mono
  intro e m
  rw [Nat.mul_comm]
  have a : Adaptive (e r) (midway F G e) M := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl
    · exact h.1
    · exact h.2.1
    · exact h.2.2.1
    exact h.2.2.2
  unfold localScore
  simp only [allocate,mid_coord e m]
  exact a n l (τ e) (t e m) [13] Y eq


def repair (F : Choice) : Choice := fun n => if 13 < n ∧ n ≠ 77 then F n else F 14
theorem repair_allowed (hf : Late F) : Allowed false (repair F) := by
  intro n; unfold repair; split
  · next a => exact hf _ a.1 a.2
  exact hf _ (by decide) (by decide)

theorem thin_late {A B : Score} (h : ∀ p j n, 13 < n → n ≠ 77 → A p j n = B p j n)
    (X : Trials) (k : ∀ p ∈ X, 13 < p ∧ p ≠ 77) (j d : Nat) (hd : d = 1 ∨ 13 < d) :
    thin policy A X j d = thin policy B X j d := by
  induction X generalizing j d with
  | nil => rfl
  | cons p X ih =>
    obtain ⟨l,w⟩ := k p (by simp)
    have m : 13 < d*p := Nat.lt_of_lt_of_le l (Nat.le_mul_of_pos_left p (by omega))
    have neq : d*p ≠ 77 := by
      rcases hd with rfl|h'
      · simpa using w
      have := Nat.mul_le_mul h' l
      omega
    have a : ∀ q ∈ X, 13 < q ∧ q ≠ 77 := fun q h => k q (by simp [h])
    rw [thin,thin,h _ _ _ m neq,ih a _ _ (by omega),ih a _ _ hd,ih a _ _ hd]

theorem prices_late (r u v a b : Vec) (F G : Choice) (m : Nat) :
    thin policy (paired r u v a b F G) (strip 13 m) 0 1 =
      thin policy (paired r u v a b (repair F) (repair G)) (strip 13 m) 0 1 := by
  have hp (p) (h : p ∈ strip 13 m) : 13 < p ∧ p ≠ 77 := by
    refine ⟨(strip_mem.mp h).1,?_⟩
    rintro rfl
    have := (strip_mem.mp h).2.2.2.2 7 (by decide)
    omega
  apply thin_late _ _ hp _ _ (by decide)
  intro p j n hn ne
  simp only [paired,allocate,repair,if_pos (And.intro hn ne),
    if_pos (show 13 < n*7 ∧ n*7 ≠ 77 by omega), if_pos (show 13 < n*11 ∧ n*11 ≠ 77 by omega),
    if_pos (show 13 < n*77 ∧ n*77 ≠ 77 by omega)]

theorem loose_reduce {M n : Nat} {Y : Trials}
    (hf : Late F) (hg : Late G) (h : AllAdaptive r F G M) (lim : M ≤ 11+n)
    (v : ∀ e ∈ coords, legal (τ e) (strip 11 n))
    (eq : [13]++Y = strip 11 n) (ok : Common τ Y) (w : Vec) :
    den policy Y * target r (allocate F G 11) (allocate F G 77) (weightAt w τ [13]) ≤
      den policy Y * early r w F G τ [13] [] + thin policy (later r w F G τ [13].reverse) Y 0 1 := by
  have b := initial_bound hf hg h lim v eq w
  rw [←eq,weights ok,target,many_vs,combined_eq ok,List.append_nil,Nat.mul_assoc] at b
  exact Nat.le_of_mul_le_mul_left b (Nat.pow_pos (by decide))

variable {r u l v w b x : Vec} {V X : List Vec} {s t : Ticket} {Z : Nat}

theorem loose_exclude (h : test r u l w b V X s t Z) (hv : v ∈ V) (hx : x ∈ X) : ¬Loose r u v x := by
  rintro ⟨F,G,M,hf,hg,rfl,rfl,rfl,need⟩
  simp only [test,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨small,hh⟩,hX⟩,cs⟩,ct⟩ := h
  obtain ⟨ha,hb,hc,hd,amount⟩ := hh _ hv
  have low : below l (allocate F G 77) := by
    intro e he
    simp only [coords,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl|rfl <;> assumption
  obtain ⟨cm,valid⟩ := legal13 small (262131+M)
  have a := loose_reduce hf hg (adaptive need) (by omega) valid (split13 _) cm (Twenty.triple w)
  let Y := strip 13 (262131+M)
  have fee : early r (Twenty.triple w) F G (sched13 b) [13] [] + s.Z + t.Z ≤ Z := by
    apply Nat.le_trans _ (hX _ hx)
    simp only [early,subsets,Nat.add_zero]
    have eq : weightAt (Twenty.triple w) (sched13 b) [] = Twenty.triple w := by simp [weightAt,baseDen]
    rw [eq]
    exact Nat.add_le_add (Nat.add_le_add (menu13 (r := r) (u := allocate F G 11) (X := allocate F G 13) (w := w) b low) (Nat.le_refl _)) (Nat.le_refl _)
  have cut := Nat.mul_le_mul_left (den policy Y) (Nat.le_trans fee amount)
  have left := pair_price (repair_allowed hf) (repair_allowed hg) low cs M
  have right := pair_price (F := repair (times13 F)) (G := repair (times13 G)) (repair_allowed (fun n hn _ => hf (n*13) (by omega) (by omega))) (repair_allowed (fun n hn _ => hg (n*13) (by omega) (by omega))) low ct M
  have eq : later r (Twenty.triple w) F G (sched13 b) [13].reverse =
      fun p j n => paired r (allocate F G 11) (allocate F G 77) (ordinary w b) (doubleW w) F G p j n +
      paired r (allocate F G 11) (allocate F G 77) zeroW (doubleW w) (times13 F) (times13 G) p j n :=
    funext fun p => funext fun j => funext fun n => later13 r w b F G p j n
  rw [eq,thin_plus,prices_late,prices_late _ _ _ _ _ (times13 F)] at a
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_comm _ s.Z,Nat.mul_comm _ t.Z] at cut
  unfold Y at cut
  omega

end NDCSGeneral.Q3.After
