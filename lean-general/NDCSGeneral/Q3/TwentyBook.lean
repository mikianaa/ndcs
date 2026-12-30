import NDCSGeneral.Q3.TwentySaving

namespace NDCSGeneral.Q3.Twenty
open DP Sieve Three Grid

open Tail

def key (x : Vec) := x.a*1000+x.b*100+x.c*10+x.d
def lock (L : List (Nat × List Nat)) (x : Vec) := (L.lookup (key x)).getD []
def priceFor (Q : Book) (F : Choice) (p j d : Nat) := tariff (Q (F d)) p j

def Tables (r u w : Vec) (U : List Nat) (Q : Book) :=
  ∀ x ∈ options false, ∀ k, limitAt r u w x k ≤ read (Q x) k ∧ read (Q x) k ≤ read U k

def checkBook (r u w : Vec) (U : List Nat) (C : Curve) (Q : Book) :=
  decide (U.length = 20) && U.all (fun a => decide (a ≤ read U 0)) &&
  C.all (fun a => decide (a.1 ≤ 20)) &&
  ((List.range 20).all fun k => decide (curve C (knot k) = read U k)) &&
  (options false).all fun x => decide ((Q x).length = 20) &&
    (List.range 20).all fun k =>
      decide (limitAt r u w x k ≤ read (Q x) k) && decide (read (Q x) k ≤ read U k)

theorem zero_max (f : Vec → Nat) (z : ∀ x ∈ options false, f x = 0) : peak f = 0 := by
  suffices ∀ L : List Vec, (∀ x ∈ L, f x = 0) → (L.map f).foldl max 0 = 0 from this _ z
  intro L
  induction L with
  | nil => simp
  | cons x L ih =>
    intro h
    rw [List.map_cons,List.foldl_cons,h x (by simp),Nat.max_self]
    exact ih fun y m => h y (List.mem_cons_of_mem _ m)

theorem limit_zero {k : Nat} (hk : 20 ≤ k) (r u w : Vec) {x : Vec}
    (h : x ∈ options false) : limitAt r u w x k = 0 := by
  have vanish (y : Vec) (hy : y ∈ options false) :
      base r u w x k = 0 ∧ withY u w x k y = 0 ∧ withZ r w x k y = 0 ∧ withT w x k y = 0 := by
    obtain ⟨a,b,c,d⟩ := option_bound h
    obtain ⟨i,j,m,n⟩ := option_bound hy
    simp only [base,withY,withZ,withT,vs,knot]
    simp only [Nat.sub_eq_zero_of_le (show x.a ≤ k by omega),
      Nat.sub_eq_zero_of_le (show x.a+y.a ≤ k by omega),
      Nat.sub_eq_zero_of_le (show x.a+3*y.a ≤ k by omega),
      Nat.sub_eq_zero_of_le (show x.b ≤ k by omega),
      Nat.sub_eq_zero_of_le (show x.b+y.b ≤ k by omega),
      Nat.sub_eq_zero_of_le (show x.b+3*y.b ≤ k by omega),
      Nat.sub_eq_zero_of_le (show x.c ≤ k by omega),
      Nat.sub_eq_zero_of_le (show x.c+y.c ≤ k by omega),
      Nat.sub_eq_zero_of_le (show x.c+3*y.c ≤ k by omega),
      Nat.sub_eq_zero_of_le (show x.d ≤ k by omega),
      Nat.sub_eq_zero_of_le (show x.d+y.d ≤ k by omega),
      Nat.sub_eq_zero_of_le (show x.d+3*y.d ≤ k by omega),Nat.mul_zero,Nat.add_zero,and_self]
  rw [limitAt,(vanish x h).1,zero_max _ (fun y hy => (vanish y hy).2.1),
    zero_max _ (fun y hy => (vanish y hy).2.2.1),zero_max _ (fun y hy => (vanish y hy).2.2.2)]

variable {r u w : Vec} {U : List Nat} {C : Curve} {Q : Book} {F G : Choice}

theorem book_sound (ok : checkBook r u w U C Q) :
    Shape U ∧ Fits C U ∧ Tables r u w U Q := by
  simp only [checkBook,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,List.mem_range] at ok
  obtain ⟨⟨⟨⟨l,m⟩,c⟩,h⟩,z⟩ := ok
  refine ⟨⟨l,?_⟩,?_,?_⟩
  · intro k
    by_cases e : k < U.length
    · simpa [DP.read,e] using m _ (List.getElem_mem e)
    simp [DP.read,List.getElem?_eq_none (Nat.le_of_not_gt e)]
  · intro k
    by_cases e : k < 20
    · exact h _ e
    rw [above l (Nat.le_of_not_gt e)]
    clear h
    induction C with
    | nil => rfl
    | cons z T ih =>
      obtain ⟨i,a⟩ := z
      have v : i ≤ 20 := c (i,a) (by simp)
      rw [curve,ih (fun z m => c _ (List.mem_cons_of_mem _ m)),knot,Nat.sub_eq_zero_of_le (by omega)]
      simp
  intro x hx k
  by_cases e : k < 20
  · exact (z x hx).2 k e
  have l' := Nat.le_of_not_gt e
  rw [above (z x hx).1 l',limit_zero l' _ _ _ hx]
  simp

theorem bound_book (hf : Allowed false F) (hg : Allowed false G) (t : Tables r u w U Q)
    (p j n : Nat) : 2*offer20 r u (allocate F G 77) w F G p j n ≤
      priceFor Q F p j n + priceFor Q G p j n := by
  have pt (H : Choice) (hh : Allowed false H) (k : Nat) :
      whole r u (allocate F G 77) w (H n) (H (n*7)) (H (n*11)) (H (n*77)) (knot k) ≤
        read (Q (H n)) k :=
    Nat.le_trans (bound4 _ _ _ _ _ _ _ _ _ (fun e m => (tiny e m (hf 77) (hg 77)).1)
      (hh _) (hh _) (hh _)) (t _ (hh n) k).1
  let f := whole r u (allocate F G 77) w (allocate F G n) (allocate F G (n*7))
    (allocate F G (n*11)) (allocate F G (n*77))
  have knt (k : Nat) : 2*f (knot k) ≤ read (Q (F n)) k + read (Q (G n)) k :=
    Nat.le_trans (middle_whole ..) (Nat.add_le_add (pt F hf k) (pt G hg k))
  let e := 2*2^j
  have he : 0 < e := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
  let a := policy p/e
  let b := policy p%e
  have eq : scaleAt p j = fun x => (e-b)*knot a x + b*knot (a+1) x :=
    funext (interpolated e (policy p) he)
  have z := Nat.add_le_add (Nat.mul_le_mul_left (e-b) (knt a)) (Nat.mul_le_mul_left b (knt (a+1)))
  simp only [Nat.mul_add,Nat.mul_left_comm _ 2] at z
  rw [offer20,eq,whole_linear,Nat.mul_add]
  change _ ≤ (e-b)*read (Q (F n)) a + b*read (Q (F n)) (a+1) +
    ((e-b)*read (Q (G n)) a + b*read (Q (G n)) (a+1))
  unfold f at z; omega

theorem paid_book (hf : Allowed false F) (h : Tables r u w U Q) (X : Trials) :
    thin policy (priceFor Q F) X 0 1 + thin policy (gap U Q F) X 0 1 =
      thin policy (fun p j _ => tariff U p j) X 0 1 := by
  have e := thin_linear (τ := policy) (priceFor Q F) (gap U Q F) 1 1 X 0 1
  simp only [Nat.one_mul] at e
  rw [←e]; congr 1; funext p j n
  apply Nat.add_sub_of_le
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (h _ (hf n) _).2)
    (Nat.mul_le_mul_left _ (h _ (hf n) _).2)

def testBook (r u w : Vec) (U : List Nat) (C : Curve) (Q : Book) (n Z : Nat) :=
  checkBook r u w U C Q && decide (n ≤ 262133) &&
  decide (weight * value meter128.bins U + rate 0 * moment3 C * meter128.st.cube <
    weight * (weight * Z + collect U Q (segment 11 n) []))


theorem quoteBook {n Z : Nat} (h : testBook r u w U C Q n Z) (hf : Allowed false F) (m : Nat) :
    thin policy (priceFor Q F) (strip 11 (262133+m)) 0 1 < Z * den policy (strip 11 (262133+m)) := by
  simp only [testBook,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨ok,le⟩,margin⟩ := h
  obtain ⟨shape,fits,peak⟩ := book_sound ok
  let Y := strip 262144 m
  have a := collect_price (Q := Q) (U := U) hf n le
  obtain ⟨b,c⟩ := grid_total shape
  have eq : scan route seed = meter128 := twenty_scan
  rw [eq] at b c
  rw [←thin_bill _ _ _ 1,show ([] : Trials).length = 0 from rfl,←paid_book hf peak] at b
  have v : valid policy route := valid_policy _ _
  have lt := gap_algebra b a c (den_pos v) margin
  have z := continuation_price C route Y v (limit_policy m)
  rw [correct_price fits,←paid_book hf peak,←paid_book hf peak] at z
  have pos : 0 < den policy Y := den_pos (valid_policy _ _)
  have ex : strip 11 (262133+m) = route++Y := strip_add 11 262133 m
  rw [ex,den_append]
  have nonneg : thin policy (gap U Q F) route 0 1 * den policy Y ≤
      thin policy (gap U Q F) (route++Y) 0 1 := by
    suffices ∀ X j d, thin policy (gap U Q F) X j d * den policy Y ≤
        thin policy (gap U Q F) (X++Y) j d from this route 0 1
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
    (thin policy (gap U Q F) route 0 1)] at z
  have d := Nat.mul_le_mul_left weight nonneg
  rw [Nat.add_mul,Nat.mul_assoc weight (Z * den policy route),
    Nat.mul_assoc (Z)] at k
  apply Nat.lt_of_mul_lt_mul_left (a := weight)
  omega

end NDCSGeneral.Q3.Twenty
