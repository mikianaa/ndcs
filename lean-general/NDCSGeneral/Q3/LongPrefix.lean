import NDCSGeneral.Q3.LongStage

namespace NDCSGeneral.Q3.Wide
open DP Sieve Three Cells
variable {P X D : List Nat} {p : Nat} {s : Family} {b z : Int} {high : Bool} {m : Meter}

def bank (high : Bool) (m : Meter) := if high then m.large else m.two

theorem bank_tick (high : Bool) (m : Meter) (p : Nat) :
    bank high (tick p m) = bank high m + main high p m := by cases high <;> rfl

theorem grows (high : Bool) (X : List Nat) (m : Meter) :
    m.peak ≤ (scan X m).peak ∧ bank high m ≤ bank high (scan X m) := by
  induction X generalizing m with
  | nil => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | cons p X ih =>
    have h := ih (tick p m)
    exact ⟨Nat.le_trans (Nat.le_max_left ..) h.1,
      Nat.le_trans (by rw [bank_tick]; exact Nat.le_add_right .. : bank high m ≤ bank high (tick p m)) h.2⟩

def budget (high : Bool) (D X : Trials) (m : Meter) :=
  bank high (scan X m) - bank high m + spots D X * (13*weight)

theorem budget_cons (high : Bool) (D X : Trials) (m : Meter) (p : Nat) :
    budget high D (p::X) m =
    (main high p m+extra (decide (p ∈ D))) + budget high D X (tick p m) := by
  have h := (grows high X (tick p m)).2
  rw [bank_tick] at h
  have e : spots D (p::X) = spots D X + (if p ∈ D then 1 else 0) := by
    by_cases y : p ∈ D <;> simp [spots,y]
  rw [budget,budget,e,Nat.add_mul,scan,bank_tick]
  by_cases y : p ∈ D <;> simp only [extra,y,decide_true,decide_false,Bool.false_eq_true,
    if_true,if_false,Nat.one_mul,Nat.zero_mul] <;> omega

theorem prefix_rows (r : Restricted s b z high D) (nd : (P++first).Nodup)
    (pr : ∀ i ∈ P++first, Leaf i) (ord : Best first (P++first))
    (nx : X.Nodup) (px : ∀ i ∈ X, Usable i ∧ 11<i) (ds : ∀ i ∈ X, i ∉ P++first)
    (st : Bounds plan P weight lastBin m.st) (v : valid plan P)
    (ok : (scan X m).peak ≤ 13*weight) :
    weight*mass plan (P++first) (bill plan (billRow s b z) X) ≤
      den plan P*den plan X*(4*budget high D X m) := by
  induction X generalizing P m with
  | nil =>
    have e : bill plan (billRow s b z) [] = fun _ => 0 := by funext; rfl
    rw [e,zero_mass,Nat.mul_zero]; exact Nat.zero_le _
  | cons p X ih =>
    obtain ⟨hp,gt⟩ := px p (by simp)
    have hd : 2 ≤ 2*p-plan p := Nat.le_trans (by decide) (high_denom hp.1 gt)
    obtain ⟨np,nx⟩ := List.nodup_cons.mp nx
    have pre := stage r nd pr ord hp gt st v (Nat.le_trans (grows high X (tick p m)).1 ok)
    have dis := fun i u => ds i (List.mem_cons_of_mem p (l := X) u)
    have ord' : Best first ((p::P)++first) := by
      intro a ma i mi no
      rcases List.mem_cons.mp mi with rfl|l
      · apply Nat.le_trans _ (high_denom hp.1 gt)
        simp [first] at ma
        rcases ma with rfl|rfl <;> decide
      exact ord a ma i l no
    have nv : valid plan (p::P) := by
      intro i u
      rcases List.mem_cons.mp u with rfl|l
      · omega
      exact v i l
    have z' := ih (P := p::P) (m := tick p m) (List.nodup_cons.mpr ⟨ds p (by simp),nd⟩)
      (by rw [List.cons_append]; intro i u; exact (List.mem_cons.mp u).elim (fun e => e ▸ hp.1) (pr _))
      ord' nx (fun i u => px i (List.mem_cons_of_mem _ u))
      (fun i u g => dis i u ((List.mem_cons.mp g).resolve_left (by rintro rfl; contradiction)))
      (advance st hd) nv ok
    rw [List.cons_append,den] at z'
    rw [bill_step,den,Nat.mul_add,Nat.mul_left_comm weight,budget_cons,Nat.mul_add 4,
      Nat.mul_add (den plan P*_)]
    apply Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_left _ pre) z')
    exact Nat.le_of_eq (by ac_rfl)

end NDCSGeneral.Q3.Wide
