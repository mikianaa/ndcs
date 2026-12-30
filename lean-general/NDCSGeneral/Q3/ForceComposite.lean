import NDCSGeneral.Q3.Actual10

namespace NDCSGeneral.Q3.Ten
open Grid Twenty Pure After Cells Dense
set_option maxHeartbeats 22000000
set_option maxRecDepth 28000

def heavy (v : Vec) := 5 ≤ v.a ∨ 5 ≤ v.b ∨ 5 ≤ v.c ∨ 5 ≤ v.d ∨
    7 ≤ v.a + v.b ∨ 7 ≤ v.c + v.d ∨ 9 ≤ v.a+v.b+v.c+v.d

def middle (v : Vec) := 3 ≤ v.a ∧ 3 ≤ v.b ∧ v ≠ ⟨3,3,2,2⟩
instance (v : Vec) : Decidable (middle v) := by unfold middle; infer_instance

theorem trace3366 :
    ∀ u ∈ incidences, ∀ x ∈ incidences, ∀ v ∈ left ⟨3,3,6,6⟩ u x, middle v := by decide +kernel

theorem lower3366 :
    ∀ i ∈ List.range 5, ∀ j ∈ List.range 5, ∀ k ∈ List.range 5, ∀ l ∈ List.range 5,
      (∃ v ∈ incidences, Dense.le ⟨i,j,k,l⟩ v) →
      (∀ v ∈ incidences, Dense.le ⟨i,j,k,l⟩ v → middle v) → 7 ≤ i+j ∨ 9 ≤ i+j+k+l := by decide +kernel

theorem projected77 {u v x : Vec} (hu : u ∈ incidences) (hx : x ∈ incidences)
    (h : representative ⟨3,3,6,6⟩ u v x) : middle v := by
  obtain ⟨σ,m,d⟩ := h
  have q := subrot m
  have y : σ ⟨3,3,6,6⟩ = ⟨3,3,6,6⟩ := by
    change σ ∈ [id,swap0132,swap1023,swap1032] at m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl <;> rfl
  rw [y] at d
  have z := trace3366 _ (inc_rotate q hu) _ (inc_rotate q hx) _ d
  change σ ∈ [id,swap0132,swap1023,swap1032] at m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  cases v
  rcases m with rfl|rfl|rfl|rfl <;>
    simp only [middle,id,swap0132,swap1023,swap1032] at z ⊢ <;> grind

variable {r : Vec} {A : Choice} {σ : Vec → Vec} {s : Family} {b : Int} {P : Board}

theorem composite77 (e : Deep.Extend A) (f : AllChoices r A)
    (m : σ ∈ rotations) (eq : σ r = ⟨3,3,6,6⟩) : heavy (A 77) := by
  have h (v : Vec) (hv : v ∈ incidences) (l : Dense.le (σ (A 77)) v) : middle v := by
    obtain ⟨w,rfl⟩ := Dense.inverse m v
    obtain ⟨K,k,p,t⟩ := e [77] (fun _ => w) (by
      intro n g; simp at g; subst n
      exact ⟨inc_back m hv,le_iff.mp ((le_rotate m).mp l)⟩)
    obtain ⟨τ,j,a,_⟩ := (f K k p σ m).2 (.inr eq)
    dsimp only at a
    rw [t 77 (by simp),eq] at a
    rw [eq] at j
    exact projected77 (inc_rotate m (k 11)) (inc_rotate m (k 13)) ⟨τ,j,a⟩
  have z : heavy (σ (A 77)) := by
    have u := Dense.possible e m 77
    generalize σ (A 77) = v at u h ⊢
    obtain ⟨i,j,k,l⟩ := v
    unfold heavy
    by_cases a : i < 5 ∧ j < 5 ∧ k < 5 ∧ l < 5
    · have w := lower3366 _ (List.mem_range.mpr a.1)
        _ (List.mem_range.mpr a.2.1) _ (List.mem_range.mpr a.2.2.1)
        _ (List.mem_range.mpr a.2.2.2) u h
      simp only; omega
    simp only; omega
  simp only [rotations,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [heavy,id,swap0132,swap1023,swap1032,swap2301,swap2310,swap3201,swap3210] at z ⊢ <;> omega

def Mandatory77 (s : Family) := s.mem 77 ∧ s.mem 385 ∧ s.mem 770 ∧ (s.mem 1155 ∨ s.mem 2310)

theorem literal77 (col : Columns false P) (dist : Distinct P) (off : Vacant s b P) (h : heavy (raw s b P 77)) :
    Mandatory77 s := by
  let m := bit (s.mem 77) + bit (s.mem 385) + bit (s.mem 770)
  let u := uses s b P 77 15 + uses s b P 77 30
  have point (j : Nat) (a : 5 ∣ j) (d : 3 ∣ j) : uses s b P 77 j ≤ 1 := by
    obtain ⟨v,hv,z⟩ := point_slot s b dist a d 77
    exact Nat.le_trans (use_le z) ((by decide : ∀ t ∈ Grid.spots, Dense.sum t ≤ 1) v hv)
  have u2 : u ≤ 2 := Nat.add_le_add (point 15 (by decide) (by decide)) (point 30 (by decide) (by decide))
  have cell (i : Cell) (hi : i ∈ [P.a,P.b,P.c,P.d]) :
      After.size s b i 77 ≤ m + bit (Visible s b i 15 77) + bit (Visible s b i 30 77) := by
    rw [count_eq (i := i) (off i hi 77)]
    have cap (j : Nat) : bit (Visible s b i j 77) ≤ bit (s.mem (j*77)) :=
      bit_mono (fun t => t.1.2.2.1)
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (cap 1) (cap 5))
      (cap 10)) (Nat.le_refl _)) (Nat.le_refl _)
  have a := cell P.a (by simp)
  have c := cell P.b (by simp)
  have d := cell P.c (by simp)
  have g := cell P.d (by simp)
  have lim : m ≤ 3 := Nat.add_le_add (Nat.add_le_add (bit_le _) (bit_le _)) (bit_le _)
  have total : Dense.sum (raw s b P 77) ≤ 2*m+2+u := by
    have base : uses s b P 77 1 ≤ 2*bit (s.mem 77)+2 := by
      by_cases y : s.mem 77
      · have cap (i : Cell) := bit_le (Visible s b i 1 77)
        have := cap P.a; have := cap P.b; have := cap P.c; have := cap P.d
        rw [show bit (s.mem 77) = 1 by simp [bit,y]]
        unfold uses; omega
      have : uses s b P 77 1 = 0 := Nat.eq_zero_of_not_pos (fun h => y (use_mem h))
      omega
    have bound (j : Nat) (d : 5 ∣ j) : uses s b P 77 j ≤ 2*bit (s.mem (j*77)) := by
      by_cases y : s.mem (j*77)
      · obtain ⟨v,hv,z⟩ := column_slot s b col d 77
        rw [show bit (s.mem (j*77)) = 1 by simp [bit,y]]
        exact Nat.le_trans (use_le z) ((by decide : ∀ t ∈ targets false, Dense.sum t ≤ 2) v hv)
      have : uses s b P 77 j = 0 := Nat.eq_zero_of_not_pos (fun h => y (use_mem h))
      omega
    have x : uses s b P 77 5 ≤ 2*bit (s.mem 385) := bound 5 (by decide)
    have y : uses s b P 77 10 ≤ 2*bit (s.mem 770) := bound 10 (by decide)
    simp only [Dense.sum,raw,count_eq (i := P.a) (off _ (by simp) 77),
      count_eq (i := P.b) (off _ (by simp) 77),count_eq (i := P.c) (off _ (by simp) 77),
      count_eq (i := P.d) (off _ (by simp) 77)]
    unfold m u uses at *
    omega
  have ok : m = 3 ∧ 0 < u := by
    simp only [heavy,raw,Dense.sum] at h total
    unfold u uses at *
    omega
  have i : s.mem 77 ∧ s.mem 385 ∧ s.mem 770 := by
    have t := ok.1
    unfold m bit at t
    split at t <;> split at t <;> split at t <;> first | omega | simp_all
  refine ⟨i.1,i.2.1,i.2.2,?_⟩
  have t := ok.2
  unfold u at t
  by_cases j : 0 < uses s b P 77 15
  · exact .inl (use_mem j)
  exact .inr (use_mem (p := 77) (j := 30) (P := P) (b := b) (by omega))

end NDCSGeneral.Q3.Ten
