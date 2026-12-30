import NDCSGeneral.Q3.RankLaw

namespace NDCSGeneral.Q3.Cells
open DP Sieve Three
variable {D P B X : List Nat} {p k : Nat} {w : State}

def spots (D X : List Nat) := (X.filter fun i => decide (i ∈ D)).length

def ticket (D B : List Nat) (k : Nat) (X : List Nat) (w : State) :=
  let z := scanRank B k X w
  z.1 + spots D X * z.2

theorem ticket_step (D B : List Nat) (k p : Nat) (X : List Nat) (w : State) :
    rankUnit B k p w (decide (p ∈ D)) + ticket D B k X (step lastBin (2*p-schedule p) w) ≤
      ticket D B k (p::X) w := by
  let a := rankUnit B k p w false
  let b := rankUnit B k p w true
  let v := scanRank B k X (step lastBin (2*p-schedule p) w)
  have e := Nat.mul_le_mul_left (spots D X) (Nat.le_max_right (b-a) v.2)
  have z : b-a ≤ max (b-a) v.2 := Nat.le_max_left .. 
  have h : spots D (p::X) = spots D X + (if p ∈ D then 1 else 0) := by
    by_cases m : p ∈ D <;> simp [spots,m]
  change rankUnit B k p w _ + (v.1 + spots D X*v.2) ≤ a+v.1+spots D (p::X)*max (b-a) v.2
  rw [h,Nat.add_mul]
  by_cases m : p ∈ D
  · rw [decide_eq_true m,if_pos m,Nat.one_mul]
    change b+_ ≤ _
    omega
  rw [decide_eq_false m,if_neg m,Nat.zero_mul]
  change a+_ ≤ _
  omega

theorem rank_prefix (nd : (P++B).Nodup) (v : valid schedule B) (ord : Best B (P++B))
    (size : D.length ≤ B.length) (nx : X.Nodup) (px : ∀ i ∈ X, Usable i)
    (ds : ∀ i ∈ X, i ∉ P++B) (best : Best B X)
    (st : Bounds schedule P weight lastBin w) (k : Nat) :
    weight * mass schedule (P++B) (bill schedule (rankedPay D k) X) ≤
      den schedule (P++B) * den schedule X * ticket D B k X w := by
  induction X generalizing P w with
  | nil =>
    have e : bill schedule (rankedPay D k) [] = fun _ => 0 := by funext; rfl
    rw [e,zero_mass,Nat.mul_zero]; exact Nat.zero_le _
  | cons p X ih =>
    have hp := px p (by simp)
    have hd : 2 ≤ 2*p-schedule p := Nat.le_trans (by decide) (floor12 hp)
    obtain ⟨np,nx⟩ := List.nodup_cons.mp nx
    have pre := ranked_unit nd v ord size hp st k
    have dis := fun i m => ds i (List.mem_cons_of_mem p (l := X) m)
    have ord' : Best B ((p::P)++B) := by
      intro a ma b mb nb
      rcases List.mem_cons.mp mb with rfl|m
      · exact best a ma _ (by simp) nb
      exact ord a ma b m nb
    have recu := ih (P := p::P) (List.nodup_cons.mpr ⟨ds p (by simp),nd⟩) ord' nx
      (fun i m => px i (List.mem_cons_of_mem _ m))
      (fun i m u => dis i m ((List.mem_cons.mp u).resolve_left (by rintro rfl; contradiction)))
      (fun a h b m => best a h b (List.mem_cons_of_mem _ m)) (advance st hd)
    rw [List.cons_append,den] at recu
    rw [bill_step,den,Nat.mul_add,Nat.mul_left_comm weight]
    apply Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_left _ pre) recu)
    apply Nat.le_trans _ (Nat.mul_le_mul_left _ (ticket_step D B k p X w))
    rw [Nat.mul_add (den schedule (P++B) * ((2*p-schedule p)*den schedule X))]
    exact Nat.le_of_eq (by ac_rfl)

theorem ranked_start (B D : List Nat) (k : Nat) :
    bill schedule (rankedPay D k) B [] ≤ bill schedule (earlyRank k) B [] := by
  apply bill_mono
  intro p _ S _
  unfold rankedPay
  split
  · exact Nat.le_refl _
  exact rank_mono (Nat.zero_le _)

theorem rank_join {K A U V C : Nat} (s : K*A ≤ K*U)
    {E H J : Nat} (t : K*E ≤ H*J*V) (z : K*U+H*V ≤ H*C) :
    K*(J*A+E) ≤ H*J*C := by
  have := Nat.mul_le_mul_left J s
  have := Nat.mul_le_mul_left J z
  grind

def rankLimit := 244*10^34

theorem rank_price (nb : B.Nodup) (v : valid schedule B) (nx : X.Nodup) (px : ∀ i ∈ X, Usable i)
    (ds : ∀ i ∈ X, i ∉ B) (best : Best B.reverse X)
    (size : D.length ≤ k) (sz : B.length = k)
    (checkPrice : let z := scanRank B.reverse k X (start weight lastBin)
            weight*bill schedule (earlyRank k) B [] + den schedule B*(z.1+k*z.2) ≤
              den schedule B*rankLimit) :
    weight*bill schedule (rankedPay D k) (B++X) [] ≤ den schedule (B++X)*rankLimit := by
  have vd : valid schedule B.reverse := fun p h => v _ (List.mem_reverse.mp h)
  have o : Best B.reverse ([]++B.reverse) := fun _ _ _ m no => False.elim (no m)
  have l : D.length ≤ B.reverse.length := by simpa [sz] using size
  have pre := rank_prefix (P := []) (B := B.reverse) ((List.reverse_perm B).nodup_iff.mpr nb) vd o l nx px
    (by simpa using ds) best initial k
  simp only [List.nil_append,den_reverse] at pre
  have e := bill_join (rankedPay D k) B X []
  rw [mass,mass,List.append_nil] at e
  rw [e,den_append]
  apply rank_join (Nat.mul_le_mul_left weight (ranked_start B D k)) pre
  apply Nat.le_trans _ checkPrice
  unfold ticket
  apply Nat.add_le_add (Nat.le_refl _)
  apply Nat.mul_le_mul_left
  apply Nat.add_le_add (Nat.le_refl _)
  apply Nat.mul_le_mul_right
  exact Nat.le_trans (slot_length (List.filter_sublist.nodup nx)
    (fun i m => of_decide_eq_true (List.mem_filter.mp m).2)) size

end NDCSGeneral.Q3.Cells
