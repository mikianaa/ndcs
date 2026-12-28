import NDCSGeneral.Q3.RolePrice

namespace NDCSGeneral.Q3.Thirteen
open DP Sieve Three Cells Forward Twelve
set_option maxHeartbeats 3000000
variable {k : Scheme} {f : Nat → Nat} {L S : Trials} {p n d w a b c : Nat} {U : ListAt}

def Legal (k : Scheme) (d w : Nat) :=
  (1 ≤ d ∧ k.pair ≤ w) ∨ (2 ≤ d ∧ k.triple ≤ w) ∨ (3 ≤ d ∧ k.more ≤ w)

def Fits (U : ListAt) (k : Scheme) (f : Nat → Nat) :=
  ∀ p L, Leaf p → (∀ i ∈ L, Leaf i) → U (List.foldl Nat.mul p L) →
    Legal k L.length (f p + (L.map f).sum)

theorem count_pos (h : Legal k d w) : 1 ≤ countAt k 0 d w := by
  unfold Legal at h
  unfold countAt
  repeat' split
  all_goals try simp only [enough]
  all_goals try split
  all_goals omega

theorem tally_bound (f : Nat → Nat) (h : ∀ L : Trials, L.Sublist S →
    U (L.foldl Nat.mul n) → Legal k (d+L.length) (w+(L.map f).sum)) :
    capacity (indicator U) S n ≤ tally k 0 (S.map f) d w := by
  induction S generalizing n d w with
  | nil =>
    rw [capacity,List.map_nil,tally]
    by_cases e : U n
    · apply Nat.le_trans (bit_le _)
      exact count_pos (by simpa using h [] .slnil e)
    rw [indicator,bit,if_neg e]; exact Nat.zero_le _
  | cons i S ih =>
    rw [capacity,List.map_cons,tally]
    apply Nat.add_le_add (ih (fun L m => h L (m.cons i)))
    apply ih
    intro L m x
    have a := h (i::L) (m.cons_cons i) x
    rw [List.length_cons,List.map_cons,List.sum_cons,←Nat.add_assoc w,
      Nat.add_comm L.length,←Nat.add_assoc] at a
    exact a

noncomputable def chargeU (U : ListAt) (p : Nat) (S : Trials) :=
  2*(2^S.length + 3*capacity (indicator U) S p) - schedule p

theorem fits_bound (h : Fits U k f) (hp : Leaf p) (ps : ∀ i ∈ S, Leaf i) :
    chargeU U p S ≤ price k f p S := by
  have z := tally_bound (S := S) (U := U) (d := 0) (w := f p) (k := k) (n := p) f
    (fun L l m => by rw [Nat.zero_add]; exact h p L hp (fun i v => ps i (l.subset v)) m)
  rw [chargeU,price,amount,List.length_map,Nat.zero_add]
  omega

theorem start_leaf (m : p ∈ beginList) : Leaf p :=
  ⟨(strip_mem.mp m).2.2.1,(strip_mem.mp m).2.2.2.2⟩

theorem pr_le {F G : Nat → Test} (m : ∀ p, Leaf p → ∀ S, (∀ i ∈ S, Leaf i) → F p S ≤ G p S) :
    bill schedule F beginList [] ≤ bill schedule G beginList [] := by
  apply bill_mono
  intro i mi R h
  exact m _ (start_leaf mi) _ (fun j u => start_leaf ((h j u).resolve_left (by simp)))

theorem fits_price (h : Fits U k f) (a : Priced (price k f) w) : Priced (chargeU U) w :=
  Nat.le_trans (Nat.mul_le_mul_left _ (pr_le (fun _ hp _ ps => fits_bound h hp ps))) a

def For (p : Nat) (L : Trials) := Leaf p ∧ ∀ i ∈ L, Leaf i

theorem occurs (m : For p L) (ha : Leaf a) (dv : a ∣ L.foldl Nat.mul p) : a ∈ p::L :=
  List.mem_cons.mpr ((leaf_fold ha m.2 dv).imp (leaf_eq ha m.1) id)

theorem in_sum (f : Nat → Nat) (h : a ∈ S) : f a + ((S.erase a).map f).sum = (S.map f).sum :=
  by
    have z {A B : Trials} (t : A.Perm B) : (A.map f).sum = (B.map f).sum := by
      induction t with
      | nil => rfl
      | cons _ _ ih => simp [ih]
      | swap => simp only [List.map_cons,List.sum_cons]; omega
      | trans _ _ ih j => exact ih.trans j
    exact (z (List.perm_cons_erase h)).symm

theorem one (ha : a ∈ S) (f : Nat → Nat) : f a ≤ (S.map f).sum :=
  Nat.le_trans (Nat.le_add_right ..) (Nat.le_of_eq (in_sum f ha))

theorem two (ha : a ∈ S) (hb : b ∈ S) (ab : a ≠ b) (f : Nat → Nat) :
    f a + f b ≤ (S.map f).sum := by
  have := one ((List.mem_erase_of_ne (Ne.symm ab)).mpr hb) f
  rw [←in_sum f ha]; omega

theorem three (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (f : Nat → Nat) : f a + f b + f c ≤ (S.map f).sum ∧ 3 ≤ S.length := by
  have := two ((List.mem_erase_of_ne (Ne.symm ab)).mpr hb)
    ((List.mem_erase_of_ne (Ne.symm ac)).mpr hc) bc f
  rw [←in_sum f ha]
  exact ⟨by omega,slot_length (L := [a,b,c]) (by simp [ab,ac,bc]) (by simp [List.cons_subset,ha,hb,hc])⟩

theorem positive (z : NoOne U) (hp : Leaf p) (m : U (L.foldl Nat.mul p)) : 1 ≤ L.length := by
  cases L with
  | nil => exact (z _ hp m).elim
  | cons => simp

theorem apart (o : Ordinary n) (hp : Leaf p) (d : p*p ∣ n) : False :=
  (Nat.ne_of_gt hp.ordinary.1) (o.2.1 _ d)

theorem edge_one (o : ∀ n, U n → Ordinary n) (h : For p L) (m : U (L.foldl Nat.mul p))
    (l : L.length = 1) : edge (lifted U) (L.foldl Nat.mul p) := by
  obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp l
  exact ⟨⟨m,m,m⟩,p,a,h.1,h.2 _ (by simp),by rintro rfl; exact apart (o _ m) h.1 (Nat.dvd_refl _),rfl⟩

theorem four_high (o : ∀ n, U n → Ordinary n) (h : For p L) (m : U (L.foldl Nat.mul p))
    (l : L.length = 2) : ThreeSet (L.foldl Nat.mul p) := by
  obtain _|⟨a,L⟩ := L
  · contradiction
  obtain ⟨b,rfl⟩ := List.length_eq_one_iff.mp (by simpa using l : L.length = 1)
  have t : Ordinary (p*a*b) := o _ m
  refine ⟨p,a,b,h.1,h.2 _ (by simp),h.2 _ (by simp),?_,?_,?_,rfl⟩
  · rintro rfl; exact apart t h.1 (Nat.dvd_mul_right ..)
  · rintro rfl; rw [Nat.mul_right_comm] at t; exact apart t h.1 (Nat.dvd_mul_right ..)
  rintro rfl; rw [Nat.mul_assoc] at t; exact apart t (h.2 _ (by simp)) (Nat.dvd_mul_left ..)

theorem one_fit (z : NoOne U) (ha : Leaf a) (all : ∀ n, U n → a ∣ n)
    (l : 1 ≤ f a) : Fits U ⟨1,1,1⟩ f := by
  intro p L hp ps m
  have := one (occurs ⟨hp,ps⟩ ha (all _ m)) f
  exact .inl ⟨positive z hp m,Nat.le_trans l this⟩

end NDCSGeneral.Q3.Thirteen
