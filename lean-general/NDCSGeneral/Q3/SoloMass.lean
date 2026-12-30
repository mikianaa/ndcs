import NDCSGeneral.Q3.Priorities

namespace NDCSGeneral.Q3.DP
open Case4 Sieve Three

variable {P X : List Nat} {p a b : Nat} {U : Slots} {m : Case4} {w : Totals}

theorem amount_max (m : Case4) (p j : Nat) (x y : Bool) :
    amount m p x y j ≤ 6*2^j := by
  cases m <;> cases x <;> cases y <;> simp [amount,units] <;> omega

theorem mixed_max (m : Case4) (p j : Nat) : mixed m p j ≤ 2*450*2^j := by
  have a := amount_max m p j false false
  have b := amount_max m p (j+1) true false
  have c := amount_max m p (j+1) false true
  have d := amount_max m p (j+2) true true
  rw [Nat.pow_succ] at b c
  rw [Nat.pow_succ,Nat.pow_succ] at d
  unfold mixed
  omega

def hist (P : List Nat) := P ++ [7,5]

theorem mixed_exact (nd : (hist P).Nodup) (m : Case4) (p : Nat) :
    mass sched (hist P) (pay m p 5 7) = mass sched P (fun S => mixed m p S.length) := by
  have e : (hist P).Perm (7::5::P) := List.perm_append_comm
  rw [mass_perm e (pay_perm _ _ _ _),mass,mass]
  obtain ⟨h7,h5⟩ := List.nodup_cons.mp (e.nodup_iff.mp nd)
  apply agree
  intro S hs
  have f : 5 ∉ S := fun h => (List.nodup_cons.mp h5).1 (hs.subset h)
  have g : 7 ∉ S := fun h => h7 (List.mem_cons_of_mem _ (hs.subset h))
  simp [Nat.add_assoc,pay,f,g,mixed,show sched 5=2 by decide,show sched 7=2 by decide]
  omega

theorem mixed_fee (h : Situation U m a b) (pr : ∀ r ∈ hist P, Leaf r)
    (nd : (hist P).Nodup) (hp : Leaf p) (st : Bounds sched P weight lastBin w.st) :
    weight*mass sched (hist P) (fun S => 2*capacity (copies [1,3,6] U) S p-sched p) ≤
      den sched (hist P)*(2*p-sched p)*unitPrice (used m a b p) p w.st := by
  have e := prime_pay nd (by simp [hist]) (by simp [hist]) h p
  rw [mixed_exact nd] at e
  have hd : 0 < 2*p-sched p := Nat.lt_of_lt_of_le (by decide) (order5 hp)
  have z := fee_bound (c := 450) st (mixed (used m a b p) p) (fun j _ => mixed_max ..) hd
  apply Nat.le_trans (Nat.mul_le_mul_left weight (Nat.le_trans _ e))
  · apply Nat.le_trans z
    apply Nat.le_trans (Nat.mul_le_mul_left (den sched P * _) (ceiling _ 96 (by decide)))
    rw [hist,den_append,show den sched [7,5]=96 by decide]
    unfold unitPrice
    exact Nat.le_of_eq (by ac_rfl)
  apply mono
  intro S hs
  exact Nat.sub_le_sub_right (Nat.mul_le_mul_left _ (plan_bound h hp (hs.nodup nd)
    (fun r m => pr _ (hs.subset m)))) _

def allowance (m : Case4) (a b : Nat) (X : List Nat) :=
  (if a ∈ X then mainCredit m else 0)+(if b ∈ X then sideCredit m else 0)

def within (w : Totals) := w.high ≤ 25*10^34 ∧ w.low ≤ 12*10^33

theorem within_earlier {mX : List Nat} (h : within (tab mX w)) : within w := by
  induction mX generalizing w with
  | nil => exact h
  | cons p X ih =>
    have k := ih (w := accrue p w) h
    simp only [within,accrue] at k
    unfold within
    omega

theorem accrue_le (h : Situation U m a b) (np : p ∉ X) (ok : within (accrue p w)) :
    total m w + unitPrice (used m a b p) p w.st + allowance m a b X ≤
    total m (accrue p w) + allowance m a b (p::X) := by
  simp only [within,accrue] at ok
  cases h <;> simp only [total,accrue,used,allowance,List.mem_cons,mainCredit,
    sideCredit,reduceCtorEq,↓reduceIte] <;> grind

theorem solo_tab (h : Situation U m a b) (pr : ∀ r ∈ hist P, Leaf r)
    (nd : (hist P).Nodup) (nx : X.Nodup) (px : ∀ r ∈ X, Leaf r)
    (dis : ∀ r ∈ X, r ∉ hist P) (st : Bounds sched P weight lastBin w.st)
    (ok : within (tab X w)) :
    weight*mass sched (hist P) (envelope sched (copies [1,3,6] U) X) +
      den sched (hist P)*den sched X*total m w ≤
      den sched (hist P)*den sched X*(total m (tab X w)+allowance m a b X) := by
  induction X generalizing P w with
  | nil =>
    have e : envelope sched (copies [1,3,6] U) [] = fun _ => 0 := by funext; rfl
    simp [e,zero_mass,tab,allowance]
  | cons p X ih =>
    have hp := px _ (by simp : p ∈ p::X)
    have hd : 2 ≤ 2*p-sched p := Nat.le_trans (by decide) (order5 hp)
    have step := mixed_fee h pr nd hp st
    obtain ⟨np,nx⟩ := List.nodup_cons.mp nx
    have k := accrue_le h np (within_earlier (mX := X) (w := accrue p w) ok)
    have r := ih (P := p::P) (w := accrue p w) (by
      change ∀ r ∈ p::hist P, Leaf r
      simp [hp]; exact pr) (List.nodup_cons.mpr ⟨dis p (by simp),nd⟩)
      nx (fun r m => px r (List.mem_cons_of_mem _ m)) (by
        intro r m
        change r ∉ p::hist P
        exact fun e => dis r (List.mem_cons_of_mem _ m)
          ((List.mem_cons.mp e).resolve_left (by rintro rfl; contradiction))) (advance st hd) ok
    rw [show hist (p::P) = p::hist P by rfl,den] at r
    rw [envelope_step,den,tab,Nat.mul_add,Nat.mul_left_comm weight]
    have g := Nat.mul_le_mul_left (den sched (hist P)*((2*p-sched p)*den sched X)) k
    have y := Nat.mul_le_mul_left (den sched X) step
    grind

end NDCSGeneral.Q3.DP
