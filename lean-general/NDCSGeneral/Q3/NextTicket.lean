import NDCSGeneral.Q3.NextUnits

namespace NDCSGeneral.Q3.Next
open DP Sieve Three Grid Pure Tail After
set_option maxHeartbeats 3000000
set_option maxRecDepth 14000
def priceFor (Q : After.Book) (F : Choice) (p j d : Nat) := tariff (Q (F d)) p j

def gap (U : List Nat) (Q : After.Book) (F : Choice) (p j d : Nat) :=
  tariff U p j - tariff (Q (F d)) p j

variable {r u l a b : Vec} {U : List Nat} {C : Curve} {Q : After.Book} {F : Choice} {t : Ticket}

theorem sound (ok : check r u l a b t) :
    After.Shape t.U ∧ Fits t.C t.U ∧ Tables r u l a b t.U t.Q ∧ t.cut ≤ 262131 ∧
    (∀ z ∈ t.C, z.1 ≤ 40) ∧
    curve t.C (DP.read amounts) < weight*t.Z + collect t.U t.Q (segment 13 t.cut) [] := by
  cases t with
  | mk U C Q n Z =>
    simp only [check,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,List.mem_range] at ok
    obtain ⟨⟨⟨⟨⟨⟨len,m⟩,c⟩,h⟩,z⟩,le⟩,mg⟩ := ok
    refine ⟨⟨len,?_⟩,?_,?_,le,c,mg⟩
    · intro k
      by_cases e : k < U.length
      · simpa [DP.read,e] using m _ (List.getElem_mem e)
      simp [DP.read,List.getElem?_eq_none (Nat.le_of_not_gt e)]
    · intro k
      by_cases e : k < 40
      · exact h _ e
      rw [After.above len (Nat.le_of_not_gt e)]
      clear h mg
      induction C with
      | nil => rfl
      | cons z T ih =>
        obtain ⟨i,a⟩ := z
        have v : i ≤ 40 := c (i,a) (by simp)
        rw [curve,ih (fun z m => c _ (List.mem_cons_of_mem _ m)),knot,Nat.sub_eq_zero_of_le (by omega)]
        simp
    intro x hx k
    by_cases e : k < 40
    · exact (z x hx).2 k e
    have l' := Nat.le_of_not_gt e
    rw [After.above (z x hx).1 l',lookup_zero (r := r) (u := u) (l := l) (a := a) (b := b) l' hx]
    simp

theorem paid_book (hf : Allowed false F) (h : Tables r u l a b U Q) (X : Trials) :
    thin policy (priceFor Q F) X 0 1 + thin policy (gap U Q F) X 0 1 =
      thin policy (fun p j _ => tariff U p j) X 0 1 := by
  have e := thin_linear (τ := policy) (priceFor Q F) (gap U Q F) 1 1 X 0 1
  simp only [Nat.one_mul] at e
  rw [←e]; congr 1; funext p j n
  apply Nat.add_sub_of_le
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (h _ (hf n) _).2)
    (Nat.mul_le_mul_left _ (h _ (hf n) _).2)


theorem curve_price (C : Curve) (size : ∀ z ∈ C, z.1 ≤ 40) (m : Nat) :
    let X := strip 13 (1048563+m)
    weight*thin policy (fun p j _ => price C p j) X 0 1 ≤ curve C (DP.read amounts)*den policy X := by
  let X := strip 13 (1048563+m)
  induction C with
  | nil =>
    have e := thin_linear (τ := policy) (fun _ _ _ => 0) (fun _ _ _ => 0) 0 0 X 0 1
    simp only [Nat.zero_mul,Nat.add_zero] at e
    change weight*thin policy (fun _ _ _ => 0) X 0 1 ≤ 0 * den policy X
    rw [e,Nat.mul_zero,Nat.zero_mul]
    exact Nat.le_refl _
  | cons t C ih =>
    obtain ⟨k,a⟩ := t
    have z := units m k (size (k,a) (by simp))
    have eq (L : Trials) : thin policy (fun p j _ => price ((k,a)::C) p j) L 0 1 =
        a*thin policy (scaled policy (fun _ => k)) L 0 1 +
        thin policy (fun p j _ => price C p j) L 0 1 := by
      have e := thin_linear (τ := policy) (scaled policy (fun _ => k)) (fun p j _ => price C p j) a 1 L 0 1
      simp only [Nat.one_mul,price,curve,scaled,scaleAt,Grid.hinge,Nat.mul_assoc] at e ⊢
      exact e

    dsimp only
    rw [eq,Nat.mul_add,Nat.mul_left_comm weight a,curve,Nat.add_mul,Nat.mul_assoc a]
    exact Nat.add_le_add (Nat.mul_le_mul_left a z) (ih (fun t l => size _ (List.mem_cons_of_mem _ l)))

theorem same (U : List Nat) (Q : After.Book) (F : Choice) (X : Trials) (l : ∀ p ∈ X, p ≤ 262144) :
    den policy X = den After.policy X ∧
    ∀ j d, thin policy (gap U Q F) X j d = thin After.policy (After.gap U Q F) X j d := by
  induction X with
  | nil => exact ⟨rfl,fun _ _ => rfl⟩
  | cons p X ih =>
    obtain ⟨a,b⟩ := ih (fun _ t => l _ (List.mem_cons_of_mem _ t))
    have eq : policy p = After.policy p := if_pos (l p (by simp))
    refine ⟨by rw [den,den,eq,a],?_⟩
    intro j d
    rw [thin,thin,a,b,b,b,eq]
    simp only [gap,After.gap,tariff,After.tariff,eq]

theorem refund (hf : Allowed false F) (n m : Nat) (le : n ≤ 262131) :
    let X := strip 13 (1048563+m)
    den policy X * collect U Q (segment 13 n) [] ≤ weight*thin policy (gap U Q F) X 0 1 := by
  obtain ⟨u,v⟩ := same U Q F After.route (fun p h => (strip_mem.mp h).2.1)
  have k := collect_price (Q := Q) (U := U) hf n le
  rw [←u,←v] at k
  have ex : strip 13 (1048563+m) = After.route ++ strip 262144 (786432+m) := by
    rw [show 1048563+m=262131+(786432+m) by omega]
    exact strip_add 13 262131 _
  dsimp only
  rw [ex,den_append,Nat.mul_right_comm]
  apply Nat.le_trans (Nat.mul_le_mul_right _ k)
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (thin_keep ..)

theorem quote (h : check r u l a b t) (hf : Allowed false F) (m : Nat) :
    thin policy (priceFor t.Q F) (strip 13 (1048563+m)) 0 1 < t.Z * den policy (strip 13 (1048563+m)) := by
  obtain ⟨_,fits,peak,le,size,margin⟩ := sound h
  have g := curve_price t.C size m
  have k := refund (Q := t.Q) (U := t.U) hf _ m le
  have d := Nat.mul_lt_mul_of_pos_right margin (den_pos (legal 13 (1048563+m)))
  dsimp only at g k
  rw [correct_price fits,←paid_book hf peak,Nat.mul_add] at g
  rw [Nat.add_mul,Nat.mul_assoc,Nat.mul_comm (After.collect _ _ (segment 13 t.cut) [])] at d
  apply Nat.lt_of_mul_lt_mul_left (a := weight)
  omega

end NDCSGeneral.Q3.Next
