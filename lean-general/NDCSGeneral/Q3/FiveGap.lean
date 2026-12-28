import NDCSGeneral.Q3.FiveFinite

namespace NDCSGeneral.Q3.Three
open DP Sieve Tail

def pointScore (a b u v : Nat) (τ : Nat → Nat) (p j x y : Nat) :=
  let f := fun r => 2*(2^j*r)-τ p
  u*b*(f ((1+x)+(1+y)) + (a-1)*f (1+x)) +
  v*a*(f ((1+(3-x))+(1+(3-y))) + (b-1)*f (1+(3-x)))

def fourMax (f : Nat → Nat) := max (max (f 0) (f 1)) (max (f 2) (f 3))

theorem fourMax_le {f : Nat → Nat} {r : Nat} (h : ∀ x, x ≤ 3 → f x ≤ r) :
    fourMax f ≤ r := by
  have := h 0 (by decide)
  have := h 1 (by decide)
  have := h 2 (by decide)
  have := h 3 (by decide)
  unfold fourMax
  omega

theorem le_fourMax (f : Nat → Nat) {x : Nat} (h : x ≤ 3) : f x ≤ fourMax f := by
  unfold fourMax
  rcases (show x=0 ∨ x=1 ∨ x=2 ∨ x=3 by omega) with rfl|rfl|rfl|rfl <;> omega

def ceiling5 (a b u v : Nat) (τ : Nat → Nat) (p j : Nat) :=
  fourMax (fun x => fourMax (fun y => pointScore a b u v τ p j x y))

variable {τ x : Nat → Nat} {a b u v : Nat}

theorem joint_le (cap : ∀ n, x n ≤ 3) (p j d : Nat) :
    jointScore a b u v τ x p j d ≤ ceiling5 a b u v τ p j := by
  have eq : jointScore a b u v τ x p j d = pointScore a b u v τ p j (x d) (x (d*7)) := by
    simp [jointScore,pointScore,rowScore,scaled,bundle,firstRow,secondRow]
  rw [eq]
  exact Nat.le_trans (le_fourMax _ (cap (d*7))) (le_fourMax (fun y => fourMax (pointScore a b u v τ p j y)) (cap d))

theorem ceiling5_cap (a b u v : Nat) (τ : Nat → Nat) (p j : Nat) :
    ceiling5 a b u v τ p j ≤ 16*((u+v)*a*b + u*b*(1-a) + v*a*(1-b))*2^j := by
  apply fourMax_le
  intro i hi
  apply fourMax_le
  intro k hk
  have lim (l : Nat) (h : l ≤ 8) : 2*(2^j*l)-τ p ≤ 16*2^j := by
    have := Nat.mul_le_mul_left (2^j) h
    omega
  have row (r z w : Nat) (hz : z ≤ 3) (hw : w ≤ 3) :
      2*(2^j*((1+z)+(1+w)))-τ p+(r-1)*(2*(2^j*(1+z))-τ p) ≤
        (1+(r-1))*(16*2^j) := by
    rw [Nat.add_mul,Nat.one_mul]
    exact Nat.add_le_add (lim _ (by omega)) (Nat.mul_le_mul_left _ (lim _ (by omega)))
  apply Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_left (u*b) (row a i k hi hk))
    (Nat.mul_le_mul_left (v*a) (row b (3-i) (3-k) (by omega) (by omega))))
  rw [show 1+(a-1)=a+(1-a) by omega,show 1+(b-1)=b+(1-b) by omega]
  exact Nat.le_of_eq (by grind)

def gap5 (a b u v : Nat) (τ x : Nat → Nat) (p j d : Nat) :=
  if p ≤ 509 then ceiling5 a b u v τ p j - jointScore a b u v τ x p j d else 0

theorem thin_mono {F G : Score} (h : ∀ p j d, F p j d ≤ G p j d) (X : List Nat) (j d : Nat) :
    thin τ F X j d ≤ thin τ G X j d := by
  induction X generalizing j d with
  | nil => exact Nat.le_refl _
  | cons p X ih =>
    rw [thin,thin]
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ (h ..))
      (ih ..)) (ih ..)) (Nat.mul_le_mul_left _ (ih ..))

theorem thin_bill (g : Nat → Nat → Nat) (X S : List Nat) (d : Nat) :
    thin τ (fun p j _ => g p j) X S.length d = bill τ (byCount g) X S := by
  induction X generalizing S d with
  | nil => rfl
  | cons p X ih =>
    rw [thin,bill,show S.length+1 = (p::S).length by rfl,ih,ih,ih]
    unfold byCount
    omega

theorem gap_upper (cap : ∀ n, x n ≤ 3) (X : List Nat) :
    thin τ (jointScore a b u v τ x) X 0 1 + thin τ (gap5 a b u v τ x) X 0 1 ≤
      bill τ (byCount (ceiling5 a b u v τ)) X [] := by
  have e := thin_linear (τ := τ) (jointScore a b u v τ x) (gap5 a b u v τ x) 1 1 X 0 1
  simp only [Nat.one_mul] at e
  rw [←e,←thin_bill _ _ _ 1]
  apply thin_mono
  intro p j d
  have z := joint_le (a := a) (b := b) (u := u) (v := v) (τ := τ) cap p j d
  unfold gap5
  split <;> omega

theorem gap_algebra {D W A B F G C R Z L : Nat}
    (base : W*(A+B) ≤ D*Z) (discount : D*L ≤ W*B)
    (cube : W*G ≤ D*C) (pos : 0 < D) (margin : W*Z+R*C < W*(W*F+L)) :
    W*A+R*G < W*(F*D) := by
  apply Nat.lt_of_mul_lt_mul_left (a := W)
  have g := Nat.mul_lt_mul_of_pos_left margin pos
  have j := Nat.mul_le_mul_left W base
  have d := Nat.mul_le_mul_left W discount
  have k := Nat.mul_le_mul_left R cube
  grind

theorem gap_prefix (h : 1 ≤ a) (l : 1 ≤ b) (z : Nat) (s : State)
    (run4 : run four (ceiling5 a b u v four) lastBin (8*((u+v)*a*b))
      (strip 7 262137) (start weight lastBin) = (z,s))
    (save : Nat)
    (discount : ∀ x, (∀ d, x d ≤ 3) →
      den four (strip 7 262137)*save ≤ weight*thin four (gap5 a b u v four x) (strip 7 262137) 0 1)
    (margin : weight*z + rate 0*cubes a b u v*s.cube <
      weight*(weight*((u+v)*a*b)+save)) : FivePrefix a b u v := by
  have pre := prefix_bound (g := ceiling5 a b u v four) (c := 8*((u+v)*a*b))
    (initial (τ := four) (W := weight) (k := lastBin)) (four_valid 262137) (by
      intro p _ j _
      have e := ceiling5_cap a b u v four p j
      rw [Nat.sub_eq_zero_of_le h,Nat.sub_eq_zero_of_le l,Nat.mul_zero,Nat.mul_zero,
        Nat.add_zero] at e
      rw [←Nat.mul_assoc 2 8]; exact e)
  rw [run4,List.append_nil] at pre
  simp only [mass,den,Nat.one_mul] at pre
  have mom (L : List Nat) (v : valid four L) : moment four L.reverse = growth four L := by
    have perm : moment four L.reverse = moment four L := by
      apply mass_perm (List.reverse_perm _)
      intro A B e
      rw [e.length_eq]
    rw [perm]
    clear perm
    induction L with
    | nil => rfl
    | cons p L ih =>
      have := v p (by simp)
      rw [moment_law (by omega : 2 ≤ 2*p-four p),growth,ih (valid_cons v)]
  intro x cap
  dsimp only
  have k := pre.2.cube
  rw [mom _ (four_valid _),den_reverse] at k
  have j := Nat.le_trans (Nat.mul_le_mul_left weight (gap_upper (τ := four)
    (a := a) (b := b) (u := u) (v := v) cap (strip 7 262137))) pre.1
  have d := discount x cap
  have pos := den_pos (four_valid 262137)
  exact gap_algebra j d k pos margin

end NDCSGeneral.Q3.Three
