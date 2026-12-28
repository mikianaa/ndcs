import NDCSGeneral.Q3.AfterTest

namespace NDCSGeneral.Q3.After
open DP Sieve Three Grid Twenty Tail

def priceFor (Q : After.Book) (F : Choice) (p j d : Nat) := tariff (Q (F d)) p j

def Tables (r u l a b : Vec) (U : List Nat) (Q : After.Book) :=
  ∀ x ∈ options false, ∀ k, lookup r u l a b x k ≤ read (Q x) k ∧ read (Q x) k ≤ read U k

variable {r u l a b : Vec} {U : List Nat} {C : Curve} {Q : After.Book} {F : Choice} {t : Ticket}

theorem lookup_zero {k : Nat} (hk : 40 ≤ k) {x : Vec} (hx : x ∈ options false) :
    lookup r u l a b x k = 0 := by
  have vanish (e : Coord) (_he : e ∈ coords) (z : Nat) (h : z ≤ 20) :
      combine a b (knot k) e z = 0 := by
    simp [combine,knot,Nat.sub_eq_zero_of_le (show z ≤ k by omega),
      Nat.sub_eq_zero_of_le (show 2*z ≤ k by omega)]
  have z (w : Vec) (f : Coord → Nat) (h : ∀ e ∈ coords, f e = 0) : vs w f = 0 := by
    simp only [vs,h Vec.a (by simp [coords]),h Vec.b (by simp [coords]),
      h Vec.c (by simp [coords]),h Vec.d (by simp [coords]),Nat.mul_zero,Nat.add_zero]
  have small (e : Coord) (he : e ∈ coords) {y : Vec} (m : y ∈ options false) : e y ≤ 5 := by
    obtain ⟨j,i,d,g⟩ := option_bound m
    simp only [coords,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl|rfl <;> assumption
  unfold lookup fourMax
  dsimp only
  have y (Y : Vec) (hy : Y ∈ options false) (c : Coord → Nat) (g : Nat) (hg : g ≤ 3) :
      vs ⟨1,1,1,1⟩ (fun e => c e * combine a b (knot k) e (e x + g*e Y)) = 0 := by
    apply z
    intro e he
    have := Nat.mul_le_mul hg (small e he hy)
    have := small e he hx
    rw [vanish e he _ (by omega),Nat.mul_zero]
  have j (Y : Vec) (hy : Y ∈ options false) :
      vs ⟨1,1,1,1⟩ (fun e => combine a b (knot k) e (e x+3*e Y)) = 0 := by
    simpa only [Nat.one_mul] using y Y hy (fun _ => 1) 3 (by decide)
  have h (Y : Vec) (hy : Y ∈ options false) (c : Coord → Nat) :
      vs ⟨1,1,1,1⟩ (fun e => c e * combine a b (knot k) e (e x+e Y)) = 0 := by
    simpa only [Nat.one_mul] using y Y hy c 1 (by decide)
  rw [zero_max _ (fun Y hy => by rw [h Y hy (fun e => 3*(10-e u)),j Y hy,Nat.add_zero]),
      zero_max _ (fun Y hy => by rw [h Y hy (fun e => 3*(e r-1)),j Y hy,Nat.add_zero]),
      zero_max _ j,Nat.add_zero]
  apply z
  intro e he
  have := small e he hx
  rw [vanish e he _ (by omega),Nat.mul_zero]

theorem sound (ok : check r u l a b t) :
    Shape t.U ∧ Fits t.C t.U ∧ Tables r u l a b t.U t.Q ∧ t.cut ≤ 262131 ∧
    weight * value meter128.bins t.U + rate 0 * moment3 t.C * meter128.st.cube <
    weight * (weight * t.Z + collect t.U t.Q (segment 13 t.cut) []) := by
  cases t with
  | mk U C Q n Z =>
    simp only [check,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,List.mem_range] at ok
    obtain ⟨⟨⟨⟨⟨⟨len,m⟩,c⟩,h⟩,z⟩,le⟩,mg⟩ := ok
    refine ⟨⟨len,?_⟩,?_,?_,le,mg⟩
    · intro k
      by_cases e : k < U.length
      · simpa [DP.read,e] using m _ (List.getElem_mem e)
      simp [DP.read,List.getElem?_eq_none (Nat.le_of_not_gt e)]
    · intro k
      by_cases e : k < 40
      · exact h _ e
      rw [above len (Nat.le_of_not_gt e)]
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
    rw [above (z x hx).1 l',lookup_zero (r := r) (u := u) (l := l) (a := a) (b := b) l' hx]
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

theorem quote (h : check r u l a b t) (hf : Allowed false F) (m : Nat) :
    thin policy (priceFor t.Q F) (strip 13 (262131+m)) 0 1 < t.Z * den policy (strip 13 (262131+m)) := by
  obtain ⟨shape,fits,peak,le,margin⟩ := sound h
  let Y := strip 262144 m
  have a := collect_price (Q := t.Q) (U := t.U) hf t.cut le
  obtain ⟨b,c⟩ := grid_total shape
  have eq : scan route seed = meter128 := after_scan
  rw [eq] at b c
  rw [←thin_bill _ _ _ 1,show ([] : Trials).length = 0 from rfl,←paid_book hf peak] at b
  have v : valid policy route := valid_policy _ _
  have lt := gap_algebra b a c (den_pos v) margin
  have z := continuation_price t.C route Y v (limit_policy m)
  rw [correct_price fits,←paid_book hf peak,←paid_book hf peak] at z
  have pos : 0 < den policy Y := den_pos (valid_policy _ _)
  have ex : strip 13 (262131+m) = route++Y := strip_add 13 262131 m
  rw [ex,den_append]
  have nonneg : thin policy (gap t.U t.Q F) route 0 1 * den policy Y ≤
      thin policy (gap t.U t.Q F) (route++Y) 0 1 := by
    suffices ∀ X j d, thin policy (gap t.U t.Q F) X j d * den policy Y ≤
        thin policy (gap t.U t.Q F) (X++Y) j d from this route 0 1
    intro X
    induction X with
    | nil => intro j d; simp [thin]
    | cons p X ih =>
      intro j d
      rw [List.cons_append,thin,thin,den_append,Nat.add_mul,Nat.add_mul,Nat.add_mul,
        Nat.mul_assoc,Nat.mul_assoc (2*p-policy p-2)]
      exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.le_refl _) (ih ..))
        (ih ..)) (Nat.mul_le_mul_left _ (ih ..))
  have k := Nat.mul_lt_mul_of_pos_right lt pos
  rw [Nat.mul_add,Nat.mul_add, Nat.add_mul,Nat.add_mul,Nat.mul_assoc weight
    (thin policy (gap t.U t.Q F) route 0 1)] at z
  have d := Nat.mul_le_mul_left weight nonneg
  rw [Nat.add_mul,Nat.mul_assoc weight (t.Z * den policy route),
    Nat.mul_assoc (t.Z)] at k
  apply Nat.lt_of_mul_lt_mul_left (a := weight)
  omega

end NDCSGeneral.Q3.After
