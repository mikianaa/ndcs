import NDCSGeneral.Q3.RetainedGrid

namespace NDCSGeneral.Q3.Pure

abbrev Active := Label → Prop
abbrev Bill := Active → Nat

structure Pools (P : Bill) : Prop where
  mono : ∀ {F G : Active}, (∀ i, F i → G i) → P F ≤ P G
  merge : ∀ {F G U C : Active}, (∀ i, F i → U i) → (∀ i, G i → U i) →
    (∀ i, F i → G i → C i) → P F + P G ≤ P U + P C

def atDigit (F : Active) (d : Digits) (p a : Nat) : Active :=
  fun i => F i ∧ (p ∣ i.2 → d i p = a)
def dropAt (F : Active) (p : Nat) : Active := fun i => F i ∧ ¬p ∣ i.2

variable {P : Bill} {F : Active} {d : Digits} {r m v : Nat} {A : List Nat} {B : Nat → List Nat}
  {L : List Label}

theorem gather (h : Pools P) (F : Active) (d : Digits) (p : Nat) (nd : A.Nodup) :
    tally A (fun a => P (atDigit F d p a)) + P (dropAt F p) ≤
      P F + A.length * P (dropAt F p) := by
  let part := fun (T : List Nat) (i : Label) => F i ∧ (p ∣ i.2 → d i p ∈ T)
  suffices tally A (fun a => P (atDigit F d p a)) + P (dropAt F p) ≤
      P (part A) + A.length*P (dropAt F p) from
    Nat.le_trans this (Nat.add_le_add_right (h.mono fun _ x => x.1) _)
  induction A with
  | nil =>
    have := h.mono (F := dropAt F p) (G := part []) fun _ x => ⟨x.1,fun k => (x.2 k).elim⟩
    simpa [tally] using this
  | cons a A ih =>
    obtain ⟨na,nd⟩ := List.nodup_cons.mp nd
    have k := h.merge (F := atDigit F d p a) (G := part A) (U := part (a::A)) (C := dropAt F p)
      (fun i x => ⟨x.1,fun e => List.mem_cons.mpr (.inl (x.2 e))⟩)
      (fun i x => ⟨x.1,fun e => List.mem_cons_of_mem _ (x.2 e)⟩)
      (fun i x y => ⟨x.1,fun e => na (x.2 e ▸ y.2 e)⟩)
    specialize ih nd
    rw [tally_cons,List.length_cons,Nat.succ_mul]; omega

def pool (r m v x y z t : Nat) :=
  ((r-1)*(m-1)-v)*x + (m-1)*y + (r-1)*z + t

theorem pool_mono (r m v : Nat) {x y z t a b c e : Nat}
    (i : x ≤ a) (j : y ≤ b) (k : z ≤ c) (l : t ≤ e) :
    pool r m v x y z t ≤ pool r m v a b c e :=
  Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ i)
    (Nat.mul_le_mul_left _ j)) (Nat.mul_le_mul_left _ k)) l

def rectangle (P : Bill) (F : Active) (r m v : Nat) :=
  pool r m v (P (dropAt (dropAt F 11) 7)) (P (dropAt F 11)) (P (dropAt F 7)) (P F)

theorem pool_rows (h : Pools P) (g : Kept F d L r m v A B) (hr : 2 ≤ r) (hv : v < m) :
    tally A (fun a => tally (B a) (fun b => P (atDigit (atDigit F d 7 a) d 11 b))) ≤
      rectangle P F r m v := by
  let X := P (dropAt (dropAt F 11) 7)
  let Y := fun a => P (atDigit (dropAt F 11) d 7 a)
  let T := fun a => P (atDigit F d 7 a)
  let cost := fun a => tally (B a) (fun b => P (atDigit (atDigit F d 7 a) d 11 b))
  have row (a) (ha : a ∈ A) : cost a + m*X ≤
      (B a).length*X + ((m-1)*Y a + T a) := by
    obtain ⟨nd,pos,le⟩ := g.cols a ha
    have eq : dropAt (atDigit F d 7 a) 11 = atDigit (dropAt F 11) d 7 a := by
      funext i; apply propext; simp only [dropAt,atDigit]; grind
    have t := gather h (atDigit F d 7 a) d 11 nd
    rw [eq] at t
    have k : X ≤ Y a := h.mono fun i e => ⟨e.1,fun q => (e.2 q).elim⟩
    have f := Nat.mul_le_mul_left (m-(B a).length) k
    rw [Nat.sub_mul,Nat.sub_mul] at f
    have u := Nat.mul_le_mul_right (Y a) le
    rw [Nat.sub_mul,Nat.one_mul]
    unfold cost; unfold X Y T at *
    omega
  have rows := tally_le row
  rw [tally_add,tally_const,tally_add,tally_add,tally_mul,g.size] at rows
  have len : tally A (fun a => (B a).length*X) + v*X = r*(m*X) := by
    have eq := congrArg (fun n => n*X) g.size2
    simp only [Nat.add_mul,Nat.mul_assoc] at eq
    rw [Nat.mul_comm _ X] at eq
    simp only [Nat.mul_comm _ X,tally_mul]; simpa only [Nat.mul_comm _ X] using eq
  have y := gather h (dropAt F 11) d 7 g.rows
  have t := gather h F d 7 g.rows
  rw [g.size] at y t
  have fy := Nat.mul_le_mul_left (m-1) y
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_left_comm (m-1) r] at fy
  have b : v ≤ (r-1)*(m-1) :=
    Nat.le_trans (by omega : v ≤ m-1) (Nat.le_mul_of_pos_left _ (by omega))
  have eq : ((r-1)*(m-1)-v)*X + v*X + (m-1)*X = r*((m-1)*X) := by
    rw [←Nat.add_mul,Nat.sub_add_cancel b,←Nat.add_mul,Nat.sub_mul,Nat.one_mul,
      Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ (by omega)),Nat.mul_assoc]
  have zz : (r-1)*P (dropAt F 7) + P (dropAt F 7) = r*P (dropAt F 7) := by
    rw [←Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega)]
  change tally A cost ≤ _
  unfold rectangle pool
  unfold X Y T at *
  omega

end NDCSGeneral.Q3.Pure
