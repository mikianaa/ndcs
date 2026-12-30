import Std

/-! Finite distortion over an arbitrary indexed list of cylinders.
All thresholds are doubled. Each step multiplies the common denominator
by 2p - t. The proof charges the deficit above the failure branch to
individual digits, avoiding a separate construction of conditional laws. -/
namespace NDCSGeneral.Q3.Sieve
open Classical

variable {α : Type}

noncomputable def count (L : List α) (F : α → Prop) : Nat :=
  (L.filter fun i => decide (F i)).length

theorem count_mono {L : List α} {F G : α → Prop}
    (h : ∀ i, F i → G i) : count L F ≤ count L G := by
  induction L with
  | nil => exact Nat.le_refl _
  | cons i L ih =>
    by_cases hf : F i
    · simpa [count,List.filter_cons,hf,h i hf] using ih
    by_cases hg : G i <;> simp [count,hf,hg] at * <;> omega

theorem count_merge {L : List α} {B F G U : α → Prop}
    (hf : ∀ i, F i → U i) (hg : ∀ i, G i → U i)
    (hb : ∀ i, F i → G i → B i) :
    count L F + count L G ≤ count L U + count L B := by
  induction L with
  | nil => exact Nat.le_refl _
  | cons i L ih =>
    have hc : (if F i then 1 else 0) + (if G i then 1 else 0) ≤
        (if U i then 1 else 0) + (if B i then 1 else 0) := by
      specialize hf i
      specialize hg i
      specialize hb i
      split <;> split <;> split <;> split <;> grind
    have cons (A : α → Prop) : count (i::L) A = count L A + (if A i then 1 else 0) := by
      by_cases ha : A i <;> simp [count,ha]
    simp only [cons]
    omega

theorem count_step {L : List α} {F G : α → Prop}
    (h : ∀ i, F i → G i) {i : α} (hi : i ∈ L) (hn : ¬ F i) (hy : G i) :
    count L F + 1 ≤ count L G := by
  induction L with
  | nil => simp at hi
  | cons j L ih =>
    rcases List.mem_cons.mp hi with rfl | hi
    · have hl := count_mono (L := L) h
      simp [count,hn,hy] at *
      omega
    specialize ih hi
    by_cases hf : F j
    · simpa [count,List.filter_cons,hf,h j hf] using ih
    by_cases hg : G j <;> simp [count,hf,hg] at * <;> omega

def touched (need : α → Nat → Prop) (qs : List Nat) (i : α) :=
  ∃ p ∈ qs, need i p

def ends (need : α → Nat → Prop) (p : Nat) (qs : List Nat) (i : α) :=
  need i p ∧ ¬ touched need qs i

def valid (t : Nat → Nat) (qs : List Nat) :=
  ∀ p ∈ qs, t p + 2 ≤ 2*p

def den (t : Nat → Nat) : List Nat → Nat
  | [] => 1
  | p :: qs => (2*p - t p) * den t qs

variable (L : List α) (need : α → Nat → Prop) (t : Nat → Nat)

/-- Aligned recurrence. A success keeps all cylinders, a failure drops
those using the pivot. The first term charges cylinders ending here. -/
noncomputable def price : List Nat → (α → Prop) → Nat
  | [], _ => 0
  | p :: qs, F =>
    (2*count L (fun i => F i ∧ ends need p qs i) - t p) * den t qs +
    2*price qs F + (2*p - t p - 2)*price qs (fun i => F i ∧ ¬need i p)

theorem price_mono {qs : List Nat} {F G : α → Prop} (h : ∀ i, F i → G i) :
    price L need t qs F ≤ price L need t qs G := by
  induction qs generalizing F G with
  | nil => exact Nat.le_refl _
  | cons p qs ih =>
    simp only [price]
    exact Nat.add_le_add (Nat.add_le_add
      (Nat.mul_le_mul_right _ (Nat.sub_le_sub_right
        (Nat.mul_le_mul_left _ (count_mono fun i hi => ⟨h i hi.1,hi.2⟩)) _))
      (Nat.mul_le_mul_left _ (ih h)))
      (Nat.mul_le_mul_left _ (ih fun i hi => ⟨h i hi.1,hi.2⟩))

theorem price_merge {qs : List Nat} {B F G U : α → Prop}
    (hf : ∀ i, F i → U i) (hg : ∀ i, G i → U i)
    (hb : ∀ i, F i → G i → B i) :
    price L need t qs F + price L need t qs G ≤
    price L need t qs U + price L need t qs B := by
  induction qs generalizing B F G U with
  | nil => exact Nat.le_refl _
  | cons p qs ih =>
    let e (A : α → Prop) := fun i => A i ∧ ends need p qs i
    have f : ∀ i, e F i → e U i := fun i h => ⟨hf i h.1,h.2⟩
    have g : ∀ i, e G i → e U i := fun i h => ⟨hg i h.1,h.2⟩
    have m := count_merge (L := L) (B := e B) f g (fun i x y => ⟨hb i x.1 y.1,x.2⟩)
    have mf := count_mono (L := L) f
    have mg := count_mono (L := L) g
    have h : (2*count L (e F) - t p) + (2*count L (e G) - t p) ≤
        (2*count L (e U) - t p) + (2*count L (e B) - t p) := by omega
    have h1 := Nat.mul_le_mul_right (den t qs) h
    have h2 := ih hf hg hb
    let d (A : α → Prop) := fun i => A i ∧ ¬need i p
    have h3 := Nat.mul_le_mul_left (2*p - t p - 2)
      (ih (F := d F) (G := d G) (U := d U) (B := d B)
        (fun i x => ⟨hf i x.1,x.2⟩) (fun i x => ⟨hg i x.1,x.2⟩)
        (fun i x y => ⟨hb i x.1 y.1,x.2⟩))
    simp only [price,Nat.add_mul,Nat.mul_add,e,d] at h1 h3 ⊢
    omega


/-- A cover by the remaining nonempty restrictions. -/
def grid (digit : α → Nat → Nat) (qs : List Nat) (F : α → Prop) :=
  ∀ x : Nat → Nat, ∃ i ∈ L, F i ∧ touched need qs i ∧
    ∀ p ∈ qs, need i p → digit i p = x p % p

theorem hinge_step (p t h a b z : Nat) (ht : t + 2 ≤ 2*p)
    (hab : b ≤ a) (hs : b + p*(z-b) ≤ a + h*(z-b)) :
    (2*p-t)*z ≤ (2*h-t)*z + 2*a + (2*p-t-2)*b := by
  have hd : 2*p-t = 2 + (2*p-t-2) := by omega
  by_cases hb : z ≤ b
  · have hl := Nat.mul_le_mul_left (2*p-t) hb
    rw [hd,Nat.add_mul,Nat.add_mul] at hl
    conv => lhs; rw [hd,Nat.add_mul]
    omega
  have hz : z = b + (z-b) := by omega
  have hm := Nat.mul_le_mul_right (z-b) (show 2*p-t + 2*h ≤ (2*h-t) + 2*p by omega)
  rw [Nat.add_mul,Nat.add_mul, Nat.mul_assoc 2 h, Nat.mul_assoc 2 p] at hm
  have hx := Nat.mul_le_mul_left (2*h-t) (show z-b ≤ z by omega)
  have hd' : (2*p-t)*z = (2*b + (2*p-t-2)*b) + (2*p-t)*(z-b) := by
    calc
      _ = (2*p-t)*(b+(z-b)) := congrArg _ hz
      _ = _ := by rw [Nat.mul_add,← Nat.add_mul,← hd]
  omega

theorem cover_price (digit : α → Nat → Nat) {qs : List Nat} {F : α → Prop}
    (nd : qs.Nodup) (ht : valid t qs) (cov : grid L need digit qs F) :
    den t qs ≤ price L need t qs F := by
  induction qs generalizing F with
  | nil =>
    obtain ⟨_,_,_,⟨_,h,_⟩,_⟩ := cov (fun _ => 0)
    contradiction
  | cons p qs ih =>
    obtain ⟨hp,hqs⟩ := List.nodup_cons.mp nd
    have hv := ht p (by simp)
    have v : valid t qs := fun q h => ht q (List.mem_cons_of_mem _ h)
    let B := fun i => F i ∧ ¬need i p
    let P := price L need t qs
    let A (k : Nat) := fun i => F i ∧ (need i p → digit i p < k)
    let G (k : Nat) := fun i => F i ∧ (need i p → digit i p = k)
    let H (k : Nat) := fun i => (F i ∧ ends need p qs i) ∧ digit i p < k
    let gap := den t qs - P B
    have base (k) : P B ≤ P (A k) :=
      price_mono L need t (fun _ h => ⟨h.1,fun h' => False.elim (h.2 h')⟩)
    have sum (k : Nat) (hk : k ≤ p) :
        P B + k*gap ≤ P (A k) + count L (H k)*gap := by
      induction k with
      | zero => simpa using Nat.le_trans (base 0) (Nat.le_add_right _ (count L (H 0)*gap))
      | succ k ind =>
        specialize ind (by omega)
        rw [Nat.succ_mul]
        have hsub : ∀ i, A k i → A (k+1) i :=
          fun _ h => ⟨h.1,fun hn => Nat.lt_succ_of_lt (h.2 hn)⟩
        have hcnt : ∀ i, H k i → H (k+1) i := fun _ h => ⟨h.1,Nat.lt_succ_of_lt h.2⟩
        by_cases bad : ∃ i ∈ L, (F i ∧ ends need p qs i) ∧ digit i p = k
        · obtain ⟨i,hi,he,heq⟩ := bad
          have c := count_step hcnt hi (fun h => Nat.ne_of_lt h.2 heq) ⟨he,by omega⟩
          have m : P (A k) ≤ P (A (k+1)) := price_mono L need t hsub
          have := Nat.mul_le_mul_right gap c
          rw [Nat.add_mul,Nat.one_mul] at this
          omega
        have tail : grid L need digit qs (G k) := by
          intro x
          obtain ⟨i,hi,hf,htouch,hx⟩ := cov (fun q => if q = p then k else x q)
          have eq (hn : need i p) : digit i p = k := by
            simpa [Nat.mod_eq_of_lt (show k < p by omega)] using hx p (by simp) hn
          refine ⟨i,hi,⟨hf,eq⟩,?_,?_⟩
          · apply Classical.byContradiction
            intro hn
            obtain ⟨q,hq,hneed⟩ := htouch
            rcases List.mem_cons.mp hq with rfl | hq
            · exact bad ⟨i,hi,⟨hf,hneed,hn⟩,eq hneed⟩
            exact hn ⟨q,hq,hneed⟩
          intro q hq hn
          have ne : q ≠ p := by rintro rfl; exact hp hq
          simpa [ne] using hx q (List.mem_cons_of_mem _ hq) hn
        have lower : den t qs ≤ P (G k) := ih hqs v tail
        have mono : P B ≤ P (G k) := price_mono L need t
          (fun _ h => ⟨h.1,fun hn => False.elim (h.2 hn)⟩)
        have merge : P (A k) + P (G k) ≤ P (A (k+1)) + P B :=
          price_merge L need t hsub (fun _ h => ⟨h.1,fun hn => Nat.lt_succ_of_le (Nat.le_of_eq (h.2 hn))⟩)
            (fun _ a g => ⟨a.1,fun hn => Nat.ne_of_lt (a.2 hn) (g.2 hn)⟩)
        have := Nat.mul_le_mul_right gap (count_mono (L := L) hcnt)
        have : P B + gap ≤ P (G k) := by unfold gap; omega
        omega
    rw [den,price]
    apply hinge_step _ _ _ _ _ _ hv (price_mono L need t (fun _ h => h.1))
    exact Nat.le_trans (sum p (Nat.le_refl _)) (Nat.add_le_add
      (price_mono L need t (fun _ h => h.1))
      (Nat.mul_le_mul_right _ (count_mono (fun _ h => h.1))))

end NDCSGeneral.Q3.Sieve
