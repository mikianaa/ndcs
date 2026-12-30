import NDCSGeneral.Q3.Arms
import NDCSGeneral.Q3.Cert

namespace NDCSGeneral.Q3.DP
open Sieve Three

variable {U : Slots} {p q j : Nat} {X S : List Nat}

/-- Above 4096 use the sparse baseline in the retained states. -/
def model (q p j : Nat) :=
  if p ≤ 4096 then alt q p j
  else if j ≤ lastBin then base sched p j else 2*3*2^j

def extra (q p : Nat) (S : List Nat) :=
  if 4096 < q then 22*single q 1 p S else 0

theorem reg_bound (j : Nat) (h : 3 ≤ j) : 4*(2+j) ≤ 3*2^j := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases e : j=2
    · subst j; decide
    specialize ih (by omega)
    rw [Nat.pow_succ]
    omega

theorem late_d (hp : 4096 < p) : 16 ≤ sched p ∧ 2000 ≤ 2*p-sched p := by
  unfold sched
  by_cases e : p ≤ 262144
  · rw [if_pos e]
    simp only [if_neg (by omega : ¬p<5),if_neg (by omega : ¬p<11),
      if_neg (by omega : ¬p<23),if_neg (by omega : ¬p<53),if_neg (by omega : ¬p<97),
      if_neg (by omega : ¬p<191),if_neg (by omega : ¬p<367),
      if_neg (by omega : ¬p<691),if_neg (by omega : ¬p<1301),if_neg (by omega : ¬p<2399)]
    split
    · omega
    split <;> omega
  rw [if_neg e]
  split <;> omega

theorem reg_late (hp : 4096 < p) : regular p j ≤ base sched p j := by
  have h := (late_d hp).1
  unfold regular base
  by_cases s : j≤2
  · rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl|rfl|rfl <;> simp <;> omega
  have := reg_bound j (by omega)
  rw [if_neg (by omega : j ≠ 0),if_neg s]
  omega

theorem model_bound (q p j : Nat) : model q p j ≤ 2*3*2^j := by
  unfold model
  split
  · unfold alt
    split
    · unfold heavy; omega
    unfold regular
    have : 0 < 2^j := Nat.pow_pos (by decide)
    split <;> (try split) <;> omega
  split
  · exact base_cap _ _
  exact Nat.le_refl _

theorem model_point (arms : star U) (nr : ∀ p, Leaf p → ¬repeated U p) :
    ∃ q, ∀ p, Leaf p → ∀ S, S.Nodup → (∀ r ∈ S, Leaf r) →
    2*capacity (copies [1,3,6] U) S p-sched p ≤ model q p S.length + extra q p S := by
  obtain ⟨q,a,b,c,hq,ha,hb,hc,qa,qb,qc,ab,ac,bc,_,_,_,rule⟩ := arms
  refine ⟨q,?_⟩
  intro p hp S nd pr
  have full : 2*capacity (copies [1,3,6] U) S p-sched p ≤ heavy p S.length := by
    have := omit_empty U S p
    have := copies_one (nr _ hp)
    unfold heavy
    omega
  have small (ne : p ≠ q) :
      2*capacity (copies [1,3,6] U) S p-sched p ≤ regular p S.length := by
    by_cases e : p=a
    · subst p
      apply arm_price hq hb hc qb qc bc _ nd pr ha ne ab ac (nr _ ha)
      intro n h
      exact (rule n h).imp_right And.right
    by_cases f : p=b
    · subst p
      apply arm_price hq ha hc qa qc ac _ nd pr hb ne e bc (nr _ hb)
      intro n h
      exact (rule n h).imp_right (fun x => ⟨x.1,x.2.2⟩)
    apply arm_price hq ha hb qa qb ab _ nd pr hp ne e f (nr _ hp)
    intro n h
    exact (rule n h).imp_right (fun x => ⟨x.1,x.2.1⟩)
  unfold model
  split
  · apply Nat.le_trans _ (Nat.le_add_right ..)
    unfold alt
    split
    · exact full
    exact small (by assumption)
  rename_i late
  have lt : 4096 < p := by omega
  split
  · by_cases e : p=q
    · subst p
      rename_i h
      simp only [extra,if_pos lt,single,Nat.mul_one,if_true]
      unfold heavy at full
      unfold base
      unfold lastBin at *
      omega
    exact Nat.le_trans (small e) (Nat.le_trans (reg_late lt) (Nat.le_add_right ..))
  have := capacity_limit (copies_max U) S p
  omega

def Fit (U : Slots) (q : Nat) (F : Nat → Test) :=
  ∀ p, Leaf p → ∀ S : List Nat, S.Nodup → (∀ r ∈ S, Leaf r) →
    2*capacity (copies [1,3,6] U) S p-sched p ≤ model q p S.length + F p S

theorem model_bill {F : Nat → Test} (h : Fit U q F) :
    ∀ X, X.Nodup → (∀ p ∈ X, Leaf p) →
    envelope sched (copies [1,3,6] U) X [] ≤
      bill sched (byCount (model q)) X [] + bill sched F X [] := by
  intro X nd pr
  rw [←bill_add]
  suffices ∀ S, S.Nodup → (∀ p ∈ S, Leaf p) → (∀ p ∈ X, p ∉ S) →
      envelope sched (copies [1,3,6] U) X S ≤
        bill sched (fun p S => byCount (model q) p S + F p S) X S from
    this [] (by simp) (by simp) (by simp)
  induction X with
  | nil => intros; exact Nat.le_refl _
  | cons p X ih =>
    obtain ⟨np,nd⟩ := List.nodup_cons.mp nd
    have hp := pr _ (by simp : p ∈ p::X)
    specialize ih nd (fun r e => pr r (List.mem_cons_of_mem _ e))
    intro S ns ps dis
    rw [envelope,Nat.add_assoc,bill]
    have rest : ∀ r ∈ X, r ∉ S := fun r e => dis r (List.mem_cons_of_mem _ e)
    refine Nat.add_le_add (Nat.mul_le_mul_right _ (h p hp S ns ps))
      (Nat.add_le_add (Nat.mul_le_mul_left _ (ih _ ?_ ?_ ?_))
        (Nat.mul_le_mul_left _ (ih _ ns ps rest)))
    · exact List.nodup_cons.mpr ⟨dis p (by simp),ns⟩
    · simp [hp]; exact ps
    intro r e
    simp only [List.mem_cons]
    exact fun g => (rest r e) (g.resolve_left (by rintro rfl; contradiction))

theorem extra_price (q : Nat) (nd : X.Nodup) (v : valid sched X) :
    2000*bill sched (extra q) X [] ≤ 44*den sched X := by
  by_cases l : 4096 < q
  · have e (S : List Nat) : bill sched (extra q) X S = 22*bill sched (single q 1) X S := by
      clear nd v
      induction X generalizing S with
      | nil => rfl
      | cons p X ih =>
        rw [bill,bill,ih,ih]
        simp only [extra,if_pos l]
        grind
    rw [e,Nat.mul_left_comm]
    have a := single_price (by decide : 0 < 1) (Nat.mul_one q) nd v
    have := Nat.le_trans (Nat.mul_le_mul_right _ (late_d l).2) a
    omega
  rw [bill_vanish [] (by intros; simp [extra,l])]
  simp


theorem run_congr {g f : Nat → Nat → Nat} {k c : Nat} {τ : Nat → Nat}
    (s : State) (eq : ∀ p ∈ X, ∀ j, j ≤ k → g p j = f p j) :
    run τ g k c X s = run τ f k c X s := by
  induction X generalizing s with
  | nil => rfl
  | cons p X ih =>
    have dots (n : Nat) (hn : n ≤ k+1) : dot (g p) s.law n = dot (f p) s.law n := by
      induction n with
      | zero => rfl
      | succ n step =>
        rw [dot,dot,step (by omega),eq p (by simp) n (by omega)]
    simp only [run,fee,dots _ (Nat.le_refl _),ih _ (fun q h => eq q (List.mem_cons_of_mem _ h))]

def radialCost := earlyCost + earlyExtra + (z64-z1)

theorem radial_runs (q : Nat) {X Y : List Nat} (nd : X.Nodup)
    (lo : ∀ p ∈ X, p ≤ 4096) (hi : ∀ p ∈ Y, 4096 < p)
    (h : compute X s0 = (z1,s1)) (t : compute (X++Y) s0 = (z64,s64))
    (fl : flex X s0 = (earlyCost,earlyExtra,s1)) :
    let z := run sched (model q) lastBin 3 (X++Y) s0
    z.1 ≤ radialCost ∧ z.2 = s64 := by
  have tail : compute Y s1 = (z64-z1,s64) := by
    unfold compute at h t ⊢
    rw [run_join,h] at t
    dsimp only at t
    obtain ⟨a,b⟩ := Prod.mk.inj t
    exact Prod.ext (by change _ = z64-z1; omega) b
  have small : run sched (model q) lastBin 3 X s0 = run sched (alt q) lastBin 3 X s0 := by
    apply run_congr
    intro p hp j _
    exact if_pos (lo p hp)
  have large : run sched (model q) lastBin 3 Y s1 = (z64-z1,s64) := by
    rw [←tail]
    apply run_congr
    intro p hp j hj
    simp [model,hj,Nat.not_le_of_gt (hi p hp)]
  have a := alt_bound q nd s0
  dsimp only at a
  rw [fl] at a
  dsimp only at a
  rw [run_join,small]
  dsimp only
  rw [a.1,large]
  simp only [and_true,radialCost]
  split at a <;> omega

theorem radial_run (q : Nat) :
    let z := run sched (model q) lastBin 3 (primes 5 262144) (start weight lastBin)
    z.1 ≤ radialCost ∧ z.2 = s64 := by
  let X := primes 5 4096
  let Y := strip 4096 258048
  have eq : primes 5 262144 = X++Y := primes_strip 4096 258048
  have pre : X = segment 0 4096 := by
    have e := primes_strip 0 4096
    rw [strip_segment (by decide),show primes 5 0 = [] by simp [primes,List.range_succ],
      List.nil_append] at e
    exact e
  have h : compute X s0 = (z1,s1) := by rw [pre]; exact chunk0.1
  have t := prefix_total
  rw [eq,show start weight lastBin = s0 by rfl] at t ⊢
  exact radial_runs q (primes_nodup _ _) (fun _ h => (primes_mem.mp h).1)
    (fun _ h => (strip_mem.mp h).1) h t (by rw [pre,early_checked])

theorem radial_margin :
    2000*(radialCost+remainder) + 44*weight < 2000*weight := by decide +kernel

theorem model_prefix {F : Nat → Test} {k : Nat} (fit : Fit U q F)
    (cost : ∀ L : List Nat, L.Nodup → valid sched L →
      2000*bill sched F L [] ≤ k*den sched L) :
    2000*weight*envelope sched (copies [1,3,6] U) (primes 5 262144) [] ≤
      (2000*radialCost+k*weight)*den sched (primes 5 262144) := by
  let X := primes 5 262144
  have h := model_bill fit
  have e := cost _ (primes_nodup _ _) (primes_valid 262144)
  have a := (prefix_bound (g := model q) (c := 3)
    (initial (τ := sched) (W := weight) (k := lastBin)) (primes_valid 262144)
    (fun p _ j _ => model_bound q p j)).1
  simp only [mass,den,Nat.one_mul] at a
  have t := Nat.le_trans a (Nat.mul_le_mul_left _ (radial_run q).1)
  apply Nat.le_trans (Nat.mul_le_mul_left _ (h X (primes_nodup _ _) (leaf_primes _)))
  rw [Nat.mul_add,Nat.mul_assoc 2000 weight,Nat.mul_comm 2000 weight,Nat.mul_assoc weight 2000]
  apply Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_left _ t) (Nat.mul_le_mul_left _ e))
  have algebra (d z w : Nat) : 2000*(d*z)+w*(k*d) = (2000*z+k*w)*d := by grind
  exact Nat.le_of_eq (algebra _ _ _)

theorem model_exact {F : Nat → Test} {k : Nat} (fit : Fit U q F)
    (cost : ∀ L : List Nat, L.Nodup → valid sched L →
      2000*bill sched F L [] ≤ k*den sched L)
    (margin : 2000*(radialCost+remainder) + k*weight < 2000*weight)
    (N : Nat) :
    envelope sched (copies [1,3,6] U) (primes 5 N) [] < den sched (primes 5 N) := by
  apply extend_price
  intro n
  let X := primes 5 262144
  let Y := strip 262144 n
  let D := den sched X
  let E := den sched Y
  let A := envelope sched (copies [1,3,6] U) X []
  let F := mass sched X.reverse (envelope sched (copies [1,3,6] U) Y)
  have p : 2000*weight*A ≤ (2000*radialCost+k*weight)*D := model_prefix fit cost
  have pre := (prefix_bound (g := base sched) (c := 3)
    (initial (τ := sched) (W := weight) (k := lastBin)) (primes_valid 262144)
    (fun p _ j _ => base_cap p j)).2
  have chk := prefix_total
  unfold compute at chk
  rw [chk,List.append_nil] at pre
  have fin := with_tail pre (tail_limit n) (by decide +kernel) (copies_max U)
  rw [den_reverse] at fin
  have f : weight*F ≤ D*E*remainder := fin
  have eq := DP.split (τ := sched) (w := copies [1,3,6] U) X Y []
  rw [mass,mass,List.append_nil] at eq
  rw [eq,den_append]
  change E*A+F < D*E
  apply Nat.lt_of_mul_lt_mul_left (a := 2000*weight)
  calc
    _ = E*(2000*weight*A) + 2000*(weight*F) := by grind
    _ ≤ E*((2000*radialCost+k*weight)*D) + 2000*(D*E*remainder) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ p) (Nat.mul_le_mul_left _ f)
    _ = (2000*(radialCost+remainder)+k*weight)*(D*E) := by grind
    _ < _ := Nat.mul_lt_mul_of_pos_right margin
      (Nat.mul_pos (den_pos (primes_valid _)) (den_pos (strip_valid _ _)))

theorem radial_exact (nr : ∀ p, Leaf p → ¬repeated U p) (arms : star U) (N : Nat) :
    envelope sched (copies [1,3,6] U) (primes 5 N) [] < den sched (primes 5 N) := by
  obtain ⟨q,h⟩ := model_point arms nr
  exact model_exact (q := q) (F := extra q) h (fun _ => extra_price q) radial_margin N

end NDCSGeneral.Q3.DP
