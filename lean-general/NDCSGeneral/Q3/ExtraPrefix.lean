import NDCSGeneral.Q3.ExtraStage
import NDCSGeneral.Q3.ExtraData

namespace NDCSGeneral.Q3.Grid
open DP Sieve Three Cells Classical
variable {u : Kind} {X P D : Trials} {w : Nat → Nat} {r : Register} {p : Nat} {a : Register → Account}

def Tracks (u : Kind) (a : Register → Account) :=
  ∀ p r, a (advanceReg p r) = update u p r.st (a r)

noncomputable def balance (u : Kind) (a : Register → Account) (D X : Trials) (r : Register) :=
  floorD (u.k-1)*((a (walk X r)).sum-(a r).sum) +
  if ∃ q ∈ X, q ∈ D then floorD u.k*(a (walk X r)).peak else 0

theorem account_grows (h : Tracks u a) (X : Trials) (r : Register) :
    (a r).sum ≤ (a (walk X r)).sum ∧ (a r).peak ≤ (a (walk X r)).peak := by
  induction X generalizing r with
  | nil => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | cons p X ih =>
    have e := ih (advanceReg p r)
    rw [h,update] at e
    exact ⟨Nat.le_trans (Nat.le_add_right ..) e.1,Nat.le_trans (Nat.le_max_left ..) e.2⟩

theorem balance_step (h : Tracks u a) (np : p ∉ X) (ds : ∀ i ∈ X, i ∉ P) (D : Trials) (r : Register) :
    payment u D P p r.st + balance u a D X (advanceReg p r) ≤ balance u a D (p::X) r := by
  have e := account_grows h X (advanceReg p r)
  rw [h,update] at e
  have l : (a (walk X (advanceReg p r))).sum - (a r).sum =
      chargeFee u u.k p r.st + ((a (walk X (advanceReg p r))).sum -
      ((a r).sum + chargeFee u u.k p r.st)) := by
    have := e.1; dsimp only at this; omega
  have f := Nat.mul_le_mul_left (floorD u.k) (Nat.le_trans (Nat.le_max_right ..) e.2)
  simp only [payment,balance,walk,h p r,update,l,Nat.mul_add]
  by_cases t : lastPaid p D P
  · have no : ¬∃ q ∈ X, q ∈ D := by
      rintro ⟨q,m,d⟩
      have n : q≠p := by rintro rfl; contradiction
      exact ds q m (t.2 ((List.mem_erase_of_ne n).mpr d))
    rw [if_pos t,if_neg no,if_pos (show ∃ q ∈ p::X, q ∈ D from ⟨p,by simp,t.1⟩)]
    omega
  rw [if_neg t]
  by_cases y : ∃ q ∈ X, q ∈ D
  · obtain ⟨q,m,d⟩ := y
    rw [if_pos (show ∃ q ∈ X, q ∈ D from ⟨q,m,d⟩),
      if_pos (show ∃ q ∈ p::X, q ∈ D from ⟨q,List.mem_cons_of_mem _ m,d⟩)]
    omega
  rw [if_neg y]; omega

theorem extra_prefix (h : Tracks u a) (hw : Supported u D w) (k : 2 ≤ u.k ∧ u.k ≤ 3)
    (nd : P.Nodup) (pr : ∀ i ∈ P, Prime i) (nx : X.Pairwise (· < ·)) (px : ∀ i ∈ X, Prime i)
    (ord : ∀ i ∈ P, ∀ j ∈ X, i<j) (st : Bounds plan P weight lastBin r.st) :
    factor u*weight*mass plan P (bill plan (increase u w) X) ≤
      den plan P*den plan X*balance u a D X r := by
  induction X generalizing P r with
  | nil =>
    have z : bill plan (increase u w) [] = fun _ => 0 := by funext; rfl
    rw [z,zero_mass,Nat.mul_zero]; exact Nat.zero_le _
  | cons p X ih =>
    have hp := px p (by simp)
    obtain ⟨lt,nx⟩ := List.pairwise_cons.mp nx
    have np : p ∉ X := fun m => Nat.lt_irrefl p (lt p m)
    have dis (i) (m : i ∈ X) (e : i ∈ P) : False := Nat.lt_irrefl i (ord i e i (by simp [m]))
    have pp : p ∉ P := fun m => Nat.lt_irrefl p (ord p m p (by simp))
    have hd : 2 ≤ 2*p-plan p := Nat.le_trans (by decide) (den_floor hp).1
    have g := extra_stage hw k nd pr hp (fun i m => ord i m _ (by simp)) st
    have recu := ih (P := p::P) (r := advanceReg p r) (List.nodup_cons.mpr ⟨pp,nd⟩)
      (by simp [hp]; exact pr) nx (fun i m => px i (List.mem_cons_of_mem _ m))
      (by
        intro i m j l
        rcases List.mem_cons.mp m with rfl|e
        · exact lt j l
        exact ord i e j (List.mem_cons_of_mem _ l)) (advance st hd)
    rw [den] at recu
    rw [bill_step,den,Nat.mul_add,Nat.mul_left_comm (factor u*weight)]
    apply Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_left _ g) recu)
    apply Nat.le_trans _ (Nat.mul_le_mul_left _ (balance_step h np dis D r))
    rw [Nat.mul_add (den plan P * ((2*p-plan p)*den plan X))]
    exact Nat.le_of_eq (by ac_rfl)

def billCap (u : Kind) (a : Register → Account) :=
  floorD (u.k-1)*(a reg128).sum+floorD u.k*(a reg128).peak

theorem extra_run (run : walk route fresh = reg128) (h : Tracks u a)
    (hw : Supported u D w) (k : 2 ≤ u.k ∧ u.k ≤ 3) {z : Nat} (l : billCap u a ≤ factor u*z) :
    weight*bill plan (increase u w) route [] ≤ den plan route*z := by
  have nx : route.Pairwise (· < ·) := by
    unfold route strip
    exact List.Pairwise.filter _ List.pairwise_lt_range'
  have px : ∀ i ∈ route, Prime i :=
    fun i m => ⟨(usable_strip (a:=7) (by decide) m).1,(strip_mem.mp m).1⟩
  have e := extra_prefix (r := fresh) (P := []) h hw k (by simp) (by simp) nx px (by simp) initial
  rw [mass,den,Nat.one_mul] at e
  have fp : 0 < factor u := by unfold factor floorD; repeat' first | split | decide
  apply Nat.le_of_mul_le_mul_left _ fp
  rw [←Nat.mul_assoc,Nat.mul_left_comm (factor u) (den plan route)]
  apply Nat.le_trans e
  apply Nat.mul_le_mul_left
  apply Nat.le_trans _ l
  unfold balance billCap
  rw [run]; apply Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.sub_le ..))
  split
  · exact Nat.le_refl _
  exact Nat.zero_le _

end NDCSGeneral.Q3.Grid
