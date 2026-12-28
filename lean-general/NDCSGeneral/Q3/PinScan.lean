import NDCSGeneral.Q3.PinSort

namespace NDCSGeneral.Q3.Thirteen
open DP Sieve Three Cells
set_option maxHeartbeats 16000000
set_option maxRecDepth 48000

namespace Pin
open DP Sieve Three Cells
set_option maxHeartbeats 4000000
set_option maxRecDepth 35000
variable {q : Quote} {f : Nat → Nat} {P S X : Trials} {p : Nat} {w : State}

theorem blend (nd : (P++head4.reverse).Nodup) (h : Ready q f) (l : Late P) (p : Nat) :
    mass schedule (P++head4.reverse) (price q.k f p) ≤
      mass schedule P (fun S => mix q (schedule p) (f p) S.length) := by
  apply Nat.le_trans (h.prefer P nd l (schedule p) (f p))
  rw [tensor]
  apply mono
  intro S hs
  unfold mix
  apply mono
  intro T _
  have z : S.map q.ref = List.replicate S.length 0 := by
    apply List.eq_replicate_iff.mpr
    exact ⟨List.length_map _,fun i m => by
      obtain ⟨a,ma,rfl⟩ := List.mem_map.mp m
      exact h.zero a (l a (hs.subset ma)).1⟩
  rw [pass,List.map_append,z,zero_amount]; exact Nat.le_refl _

theorem mixture (q : Quote) (t y j : Nat) : mix q t y j ≤ 2*(den schedule head4*(4*2^head4.length))*2^j := by
  have v : valid schedule head4.reverse := by
    intro i m
    simp [head4] at m
    rcases m with rfl|rfl|rfl|rfl <;> decide
  have n := normal v (2*4*2^(j+head4.length))
  apply Nat.le_trans (m := mass schedule head4.reverse (fun _ => 2*4*2^(j+head4.length)))
  · apply mono
    intro S hs
    apply Nat.le_trans (amount_lim ..)
    apply Nat.mul_le_mul_left
    apply Nat.pow_le_pow_right (by decide)
    have := hs.length_le
    simp only [List.length_reverse] at this
    rw [List.length_map]; omega
  rw [n,den_reverse,Nat.pow_add]; exact Nat.le_of_eq (by ac_rfl)

theorem unit_bound (nd : (P++head4.reverse).Nodup) (l : Late P) (h : Ready q f)
    (hp : 2 ≤ 2*p-schedule p) (st : Bounds schedule P weight lastBin w) :
    weight*mass schedule (P++head4.reverse) (price q.k f p) ≤
      den schedule (P++head4.reverse)*(2*p-schedule p)*unit q p w (f p) := by
  have v : 0 < den schedule head4 := by decide
  have z := fee_bound (c := den schedule head4*(4*2^head4.length)) st
    (mix q (schedule p) (f p)) (fun j _ => mixture ..) (by omega : 0 < 2*p-schedule p)
  apply Nat.le_trans (Nat.mul_le_mul_left _ (blend nd h l p))
  apply Nat.le_trans z
  apply Nat.le_trans (Nat.mul_le_mul_left _ (ceiling _ _ v))
  rw [den_append,den_reverse]
  unfold unit
  exact Nat.le_of_eq (by ac_rfl)

def debit (f : Nat → Nat) (X : Trials) (b : Bill) :=
  b.base + freq f 1 X * b.add1 + freq f 4 X * b.add4

theorem next (h : Ready q f) (m : 13 < p) (b : Bill) :
    unit q p w (f p) + debit f X b ≤ debit f (p::X) (merge (point q p w) b) := by
  have a := h.upper p m
  simp only [debit,freq_step,merge,point,Nat.add_mul]
  have x (z : Nat) := Nat.mul_le_mul_left (freq f 1 X) (Nat.le_max_right z b.add1)
  have y (z : Nat) := Nat.mul_le_mul_left (freq f 4 X) (Nat.le_max_right z b.add4)
  specialize x (if 1 ≤ q.top then unit q p w 1-unit q p w 0 else 0)
  specialize y (if 4 ≤ q.top then unit q p w 4-unit q p w 0 else 0)
  rcases h.color p with e|e|e
  · simp only [e,show ¬0=1 by decide,show ¬0=4 by decide,↓reduceIte,Nat.zero_mul]; omega
  · rw [e] at a ⊢
    rw [if_pos a] at x ⊢
    simp only [↓reduceIte,show ¬1=4 by decide,Nat.one_mul,Nat.zero_mul]; omega
  rw [e] at a ⊢
  rw [if_pos a] at y ⊢
  simp only [↓reduceIte,show ¬4=1 by decide,Nat.one_mul,Nat.zero_mul]; omega

theorem pay_scan (nd : (P++head4.reverse).Nodup) (l : Late P) (h : Ready q f)
    (st : Bounds schedule P weight lastBin w) (nx : X.Nodup) (lx : Late X)
    (ds : ∀ i ∈ X, i ∉ P++head4.reverse) :
    weight*mass schedule (P++head4.reverse) (bill schedule (price q.k f) X) ≤
      den schedule (P++head4.reverse)*den schedule X*debit f X (scan q X w).1 := by
  induction X generalizing P w with
  | nil =>
    have e : bill schedule (price q.k f) [] = fun _ => 0 := by funext; rfl
    rw [e,zero_mass,Nat.mul_zero]; exact Nat.zero_le _
  | cons p X ih =>
    obtain ⟨m,d⟩ := lx p (by simp)
    have hd : 2 ≤ 2*p-schedule p := by omega
    obtain ⟨np,nx⟩ := List.nodup_cons.mp nx
    have pre := unit_bound nd l h hd st
    have dis := fun i m => ds i (List.mem_cons_of_mem p (l := X) m)
    have l' : Late (p::P) := by
      intro i mi; rcases List.mem_cons.mp mi with rfl|mi
      · exact ⟨m,d⟩
      exact l _ mi
    have recu := ih (P := p::P) (List.nodup_cons.mpr ⟨ds p (by simp),nd⟩) l' (advance st hd) nx
      (fun i s => lx i (List.mem_cons_of_mem _ s))
      (fun i a u => dis i a ((List.mem_cons.mp u).resolve_left (by rintro rfl; contradiction)))
    rw [List.cons_append,den] at recu
    rw [bill_step,den,Nat.mul_add,Nat.mul_left_comm weight]
    apply Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_left _ pre) recu)
    apply Nat.le_trans _ (Nat.mul_le_mul_left _ (next h m _))
    rw [Nat.mul_add (den schedule (P++head4.reverse) * ((2*p-schedule p)*den schedule X))]
    exact Nat.le_of_eq (by congr 1 <;> ac_rfl)


end Pin

end NDCSGeneral.Q3.Thirteen
