import NDCSGeneral.Q3.TwentyJoint

namespace NDCSGeneral.Q3.Twenty
open Grid Sieve DP Three Tail

def Laws (r u v w : Vec) (U : List Nat) :=
  ∀ X ∈ options false, ∀ Y ∈ options false, ∀ A ∈ options false, ∀ B ∈ options false,
  ∀ C ∈ options false, ∀ D ∈ options false, ∀ E ∈ options false, ∀ F ∈ options false,
  ∀ k, whole r u v w (mid X Y) (mid A B) (mid C D) (mid E F) (knot k) ≤ read U k

theorem tiny (e : Coord) (m : e ∈ [Vec.a,Vec.b,Vec.c,Vec.d]) {X Y : Vec}
    (x : X ∈ options false) (y : Y ∈ options false) : 1 ≤ e (mid X Y) ∧ e (mid X Y) ≤ 5 := by
  have t : ∀ a ∈ options false, ∀ b ∈ options false,
      let c := mid a b
      (1 ≤ c.a ∧ c.a ≤ 5) ∧ (1 ≤ c.b ∧ c.b ≤ 5) ∧
      (1 ≤ c.c ∧ c.c ≤ 5) ∧ (1 ≤ c.d ∧ c.d ≤ 5) := by decide +kernel
  obtain ⟨a,b,c,d⟩ := t _ x _ y
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl <;> assumption

variable {r u v w : Vec} {U : List Nat} {K : Curve} {Z : Nat}

theorem check_laws (ok : test20 r u w U K Z) {a b : Vec} (ha : a ∈ options false)
    (hb : b ∈ options false) :
    Shape U ∧ Fits K U ∧ Laws r u (mid a b) w U ∧ Z ≤ target r u (mid a b) w ∧
    weight * value meter128.bins U + rate 0 * moment3 K * meter128.st.cube < weight * (weight * Z) := by
  simp only [test20,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,List.mem_range] at ok
  obtain ⟨⟨⟨⟨⟨l,m⟩,c⟩,h⟩,z⟩,p⟩ := ok
  refine ⟨⟨l,?_⟩,?_,?_,z a ha b hb,p⟩
  · intro k
    by_cases e : k < U.length
    · simpa [DP.read,e] using m _ (List.getElem_mem e)
    simp [DP.read,List.getElem?_eq_none (Nat.le_of_not_gt e)]
  · intro k
    by_cases e : k < 20
    · exact (h _ e).1
    rw [above l (Nat.le_of_not_gt e)]
    clear h p
    induction K with
    | nil => rfl
    | cons z T ih =>
      obtain ⟨i,a⟩ := z
      have v : i ≤ 20 := c (i,a) (by simp)
      rw [curve,ih (fun z m => c _ (List.mem_cons_of_mem _ m)),knot,Nat.sub_eq_zero_of_le (by omega)]
      simp
  intro X x Y y A i B j C f D g E s F t k
  by_cases e : k < 20
  · have up {I J L N : Vec} (hi : I ∈ options false) (hj : J ∈ options false)
        (hl : L ∈ options false) (hn : N ∈ options false) :
        whole r u (mid a b) w I J L N (knot k) ≤ read U k :=
      Nat.le_trans (bound4 _ _ _ _ _ _ _ _ _ (fun e m => (tiny e m ha hb).1) hj hl hn) ((h _ e).2 I hi)
    have := up x i f s
    have := up y j g t
    have := middle_whole r u (mid a b) w X A C E Y B D F k
    omega
  have zero (d : Coord) (m : d ∈ [Vec.a,Vec.b,Vec.c,Vec.d]) :
      Pure.bill (d r) (11-d u) (d (mid a b)) (knot k)
        (d (mid X Y)) (d (mid A B)) (d (mid C D)) (d (mid E F)) = 0 := by
    have := tiny d m x y; have := tiny d m i j; have := tiny d m f g; have := tiny d m s t
    unfold Pure.bill Pure.pool knot
    rw [Nat.sub_eq_zero_of_le (show d (mid X Y) ≤ k by omega),
        Nat.sub_eq_zero_of_le (show d (mid X Y)+d (mid A B) ≤ k by omega),
        Nat.sub_eq_zero_of_le (show d (mid X Y)+d (mid C D) ≤ k by omega),
        Nat.sub_eq_zero_of_le (show d (mid X Y)+d (mid A B)+d (mid C D)+d (mid E F) ≤ k by omega)]
    simp
  simp only [whole,vs,zero Vec.a (by simp),zero Vec.b (by simp),
    zero Vec.c (by simp),zero Vec.d (by simp),Nat.mul_zero,Nat.add_zero,Nat.zero_le]

def allocate (F G : Choice) (n : Nat) := mid (F n) (G n)
def offer20 (r u v w : Vec) (F G : Choice) (p j n : Nat) :=
  whole r u v w (allocate F G n) (allocate F G (n*7)) (allocate F G (n*11))
    (allocate F G (n*77)) (scaleAt p j)

theorem upper {F G : Choice} (hf : Allowed false F) (hg : Allowed false G)
    (h : Laws r u v w U) (p j n : Nat) : offer20 r u v w F G p j n ≤ tariff U p j := by
  let e := 2*2^j
  have he : 0 < e := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
  have eq : scaleAt p j = fun x => (e-policy p%e)*knot (policy p/e) x +
      policy p%e*knot (policy p/e+1) x := funext (interpolated e (policy p) he)
  rw [offer20,eq,whole_linear]
  have l := h _ (hf n) _ (hg n) _ (hf (n*7)) _ (hg (n*7)) _ (hf (n*11)) _ (hg (n*11))
    _ (hf (n*77)) _ (hg (n*77))
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (l _)) (Nat.mul_le_mul_left _ (l _))

theorem quoted {F G : Choice} (hf : Allowed false F) (hg : Allowed false G)
    (ok : test20 r u w U K Z) (n : Nat) :
    thin policy (offer20 r u (allocate F G 77) w F G) (strip 11 (262133+n)) 0 1 <
      target r u (allocate F G 77) w * den policy (strip 11 (262133+n)) := by
  obtain ⟨shape,fits,law,z,margin⟩ := check_laws ok (hf 77) (hg 77)
  have validX : valid policy route := valid_policy _ _ 
  let Y := strip 262144 n
  have pos : 0 < den policy Y := den_pos (valid_policy _ _)
  obtain ⟨base,cube⟩ := grid_total shape
  have eq : scan route seed = meter128 := twenty_scan
  rw [eq] at base cube
  rw [←thin_bill _ _ _ 1,show ([] : Trials).length = 0 from rfl] at base
  have lt := gap_algebra (F := Z) (Z := value meter128.bins U) (R := rate 0*moment3 K) (B := 0) (L := 0) (A := thin policy (fun p j _ => tariff U p j) route 0 1)
    (by simpa using base) (by simp) cube (den_pos validX) (by simpa using margin)
  have y := continuation_price K route Y validX (limit_policy n)
  rw [correct_price fits] at y
  rw [show strip 11 (262133+n) = route++Y from strip_add 11 262133 n,den_append]
  apply Nat.lt_of_le_of_lt (thin_mono (upper hf hg law) _ _ _)
  apply Nat.lt_of_mul_lt_mul_left (a := weight)
  apply Nat.lt_of_le_of_lt y
  apply Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right lt pos)
  rw [Nat.mul_assoc weight,Nat.mul_assoc Z]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ z)

end NDCSGeneral.Q3.Twenty
