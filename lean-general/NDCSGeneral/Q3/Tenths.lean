import NDCSGeneral.Q3.RetainedPool

/- The distortion argument with thresholds in tenths. -/
namespace NDCSGeneral.Q3.Pure
open Sieve Classical
section
variable {α : Type}

def legal (t : Nat → Nat) (qs : List Nat) :=
  ∀ p ∈ qs, t p + 10 ≤ 10*p

def baseDen (t : Nat → Nat) : List Nat → Nat
  | [] => 1
  | p :: qs => (10*p - t p) * baseDen t qs

variable (L : List α) (need : α → Nat → Prop) (t : Nat → Nat)

/-- Aligned recurrence. A success keeps all cylinders, a failure drops
those using the pivot. The first term charges cylinders ending here. -/
noncomputable def fee : List Nat → (α → Prop) → Nat
  | [], _ => 0
  | p :: qs, F =>
    (10*Sieve.count L (fun i => F i ∧ ends need p qs i) - t p) * baseDen t qs +
    10*fee qs F + (10*p - t p - 10)*fee qs (fun i => F i ∧ ¬need i p)

theorem fee_mono {qs : List Nat} {F G : α → Prop} (h : ∀ i, F i → G i) :
    fee L need t qs F ≤ fee L need t qs G := by
  induction qs generalizing F G with
  | nil => exact Nat.le_refl _
  | cons p qs ih =>
    simp only [fee]
    exact Nat.add_le_add (Nat.add_le_add
      (Nat.mul_le_mul_right _ (Nat.sub_le_sub_right
        (Nat.mul_le_mul_left _ (count_mono fun i hi => ⟨h i hi.1,hi.2⟩)) _))
      (Nat.mul_le_mul_left _ (ih h)))
      (Nat.mul_le_mul_left _ (ih fun i hi => ⟨h i hi.1,hi.2⟩))

theorem fee_merge {qs : List Nat} {B F G U : α → Prop}
    (hf : ∀ i, F i → U i) (hg : ∀ i, G i → U i)
    (hb : ∀ i, F i → G i → B i) :
    fee L need t qs F + fee L need t qs G ≤
    fee L need t qs U + fee L need t qs B := by
  induction qs generalizing B F G U with
  | nil => exact Nat.le_refl _
  | cons p qs ih =>
    let e (A : α → Prop) := fun i => A i ∧ ends need p qs i
    have f : ∀ i, e F i → e U i := fun i h => ⟨hf i h.1,h.2⟩
    have g : ∀ i, e G i → e U i := fun i h => ⟨hg i h.1,h.2⟩
    have m := count_merge (L := L) (B := e B) f g (fun i x y => ⟨hb i x.1 y.1,x.2⟩)
    have mf := count_mono (L := L) f
    have mg := count_mono (L := L) g
    have h : (10*Sieve.count L (e F) - t p) + (10*Sieve.count L (e G) - t p) ≤
        (10*Sieve.count L (e U) - t p) + (10*Sieve.count L (e B) - t p) := by omega
    have h1 := Nat.mul_le_mul_right (baseDen t qs) h
    have h2 := ih hf hg hb
    let d (A : α → Prop) := fun i => A i ∧ ¬need i p
    have h3 := Nat.mul_le_mul_left (10*p - t p - 10)
      (ih (F := d F) (G := d G) (U := d U) (B := d B)
        (fun i x => ⟨hf i x.1,x.2⟩) (fun i x => ⟨hg i x.1,x.2⟩)
        (fun i x y => ⟨hb i x.1 y.1,x.2⟩))
    simp only [fee,Nat.add_mul,Nat.mul_add,e,d] at h1 h3 ⊢
    omega


theorem hinge_step (p t h a b z : Nat) (ht : t + 10 ≤ 10*p)
    (hab : b ≤ a) (hs : b + p*(z-b) ≤ a + h*(z-b)) :
    (10*p-t)*z ≤ (10*h-t)*z + 10*a + (10*p-t-10)*b := by
  have hd : 10*p-t = 10 + (10*p-t-10) := by omega
  by_cases hb : z ≤ b
  · have hl := Nat.mul_le_mul_left (10*p-t) hb
    rw [hd,Nat.add_mul,Nat.add_mul] at hl
    conv => lhs; rw [hd,Nat.add_mul]
    omega
  have hz : z = b + (z-b) := by omega
  have hm := Nat.mul_le_mul_right (z-b) (show 10*p-t + 10*h ≤ (10*h-t) + 10*p by omega)
  rw [Nat.add_mul,Nat.add_mul, Nat.mul_assoc 10 h, Nat.mul_assoc 10 p] at hm
  have hx := Nat.mul_le_mul_left (10*h-t) (show z-b ≤ z by omega)
  have hd' : (10*p-t)*z = (10*b + (10*p-t-10)*b) + (10*p-t)*(z-b) := by
    calc
      _ = (10*p-t)*(b+(z-b)) := congrArg _ hz
      _ = _ := by rw [Nat.mul_add,← Nat.add_mul,← hd]
  omega

theorem cover_fee (digit : α → Nat → Nat) {qs : List Nat} {F : α → Prop}
    (nd : qs.Nodup) (ht : legal t qs) (cov : grid L need digit qs F) :
    baseDen t qs ≤ fee L need t qs F := by
  induction qs generalizing F with
  | nil =>
    obtain ⟨_,_,_,⟨_,h,_⟩,_⟩ := cov (fun _ => 0)
    contradiction
  | cons p qs ih =>
    obtain ⟨hp,hqs⟩ := List.nodup_cons.mp nd
    have hv := ht p (by simp)
    have v : legal t qs := fun q h => ht q (List.mem_cons_of_mem _ h)
    let B := fun i => F i ∧ ¬need i p
    let P := fee L need t qs
    let A (k : Nat) := fun i => F i ∧ (need i p → digit i p < k)
    let G (k : Nat) := fun i => F i ∧ (need i p → digit i p = k)
    let H (k : Nat) := fun i => (F i ∧ ends need p qs i) ∧ digit i p < k
    let gap := baseDen t qs - P B
    have base (k) : P B ≤ P (A k) :=
      fee_mono L need t (fun _ h => ⟨h.1,fun h' => False.elim (h.2 h')⟩)
    have sum (k : Nat) (hk : k ≤ p) :
        P B + k*gap ≤ P (A k) + Sieve.count L (H k)*gap := by
      induction k with
      | zero => simpa using Nat.le_trans (base 0) (Nat.le_add_right _ (Sieve.count L (H 0)*gap))
      | succ k ind =>
        specialize ind (by omega)
        rw [Nat.succ_mul]
        have hsub : ∀ i, A k i → A (k+1) i :=
          fun _ h => ⟨h.1,fun hn => Nat.lt_succ_of_lt (h.2 hn)⟩
        have hcnt : ∀ i, H k i → H (k+1) i := fun _ h => ⟨h.1,Nat.lt_succ_of_lt h.2⟩
        by_cases bad : ∃ i ∈ L, (F i ∧ ends need p qs i) ∧ digit i p = k
        · obtain ⟨i,hi,he,heq⟩ := bad
          have c := count_step hcnt hi (fun h => Nat.ne_of_lt h.2 heq) ⟨he,by omega⟩
          have m : P (A k) ≤ P (A (k+1)) := fee_mono L need t hsub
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
        have lower : baseDen t qs ≤ P (G k) := ih hqs v tail
        have mono : P B ≤ P (G k) := fee_mono L need t
          (fun _ h => ⟨h.1,fun hn => False.elim (h.2 hn)⟩)
        have merge : P (A k) + P (G k) ≤ P (A (k+1)) + P B :=
          fee_merge L need t hsub (fun _ h => ⟨h.1,fun hn => Nat.lt_succ_of_le (Nat.le_of_eq (h.2 hn))⟩)
            (fun _ a g => ⟨a.1,fun hn => Nat.ne_of_lt (a.2 hn) (g.2 hn)⟩)
        have := Nat.mul_le_mul_right gap (count_mono (L := L) hcnt)
        have : P B + gap ≤ P (G k) := by unfold gap; omega
        omega
    rw [baseDen,fee]
    apply hinge_step _ _ _ _ _ _ hv (fee_mono L need t (fun _ h => h.1))
    exact Nat.le_trans (sum p (Nat.le_refl _)) (Nat.add_le_add
      (fee_mono L need t (fun _ h => h.1))
      (Nat.mul_le_mul_right _ (count_mono (fun _ h => h.1))))


end

theorem fee_pools (L : List Label) (τ : Nat → Nat) (qs : List Nat) :
    Pools (fee L requires τ qs) :=
  ⟨fun h => fee_mono _ _ _ h,fun a b c => fee_merge _ _ _ a b c⟩

def envel (τ w : Nat → Nat) : List Nat → List Nat → Nat
  | [], _ => 0
  | p::qs, S => (10*capacity w S p - τ p)*baseDen τ qs +
    10*envel τ w qs (p::S) + (10*p - τ p - 10)*envel τ w qs S

variable {N p q d : Nat} {tags S qs : List Nat} {U : Nat → Nat → Prop}

theorem fee_envel {F : Nat × Nat → Prop} (τ : Nat → Nat)
    (pr : ∀ q ∈ S ++ qs, Atom q)
    (disj : ∀ q ∈ qs, q ∉ S) (nd : qs.Nodup)
    (h : ∀ i ∈ entries tags N, F i → U i.1 i.2 ∧ Sqfree i.2 ∧
      ∀ q, Atom q → q ∣ i.2 → q ∈ S ∨ q ∈ qs) :
    fee (entries tags N) requires τ qs F ≤ envel τ (copies tags U) qs S := by
  induction qs generalizing F S with
  | nil => exact Nat.le_refl _
  | cons p qs ih =>
    obtain ⟨np,nd⟩ := List.nodup_cons.mp nd
    have hp := pr p (by simp)
    have ps : ∀ q ∈ S, Atom q := fun q hq => pr q (List.mem_append_left _ hq)
    have pq : ∀ q ∈ qs, Atom q := fun q hq =>
      pr q (List.mem_append_right _ (List.mem_cons_of_mem _ hq))
    have stage : Sieve.count (entries tags N) (fun i => F i ∧ Sieve.ends requires p qs i)
        ≤ capacity (copies tags U) S p := by
      let G := fun i : Nat × Nat => U i.1 i.2 ∧ ∃ n, i.2 = 1*n ∧ eligible p S n
      have bound := stage_count (F := G) (d := 1) (N := N) (tags := tags) (U := U)
        hp (disj p (by simp)) ps (fun _ hi => hi)
      rw [Nat.one_mul] at bound
      apply Nat.le_trans _ bound
      apply count_local
      intro i hi he
      obtain ⟨hu,hs,ha⟩ := h _ hi he.1
      refine ⟨hu,i.2,by simp,hs,he.2.1,?_⟩
      intro q hq hd
      rcases ha q hq hd with e|e
      · exact .inr e
      exact .inl ((List.mem_cons.mp e).resolve_right (fun hm => he.2.2 ⟨q,hm,hd⟩))
    simp only [fee,envel]
    apply Nat.add_le_add
    · apply Nat.add_le_add
      · exact Nat.mul_le_mul_right _ (Nat.sub_le_sub_right (Nat.mul_le_mul_left 10 stage) _)
      apply Nat.mul_le_mul_left
      apply ih _ _ nd
      · intro i hi hf
        obtain ⟨hu,hs,ha⟩ := h _ hi hf
        refine ⟨hu,hs,?_⟩
        intro q hq hd
        have := ha q hq hd
        simp only [List.mem_cons] at *
        grind
      · intro q hq
        rcases List.mem_append.mp hq with e|e
        · rcases List.mem_cons.mp e with rfl|e
          · exact hp
          exact ps q e
        exact pq q e
      intro q hq e
      rcases List.mem_cons.mp e with rfl|e
      · exact np hq
      exact disj q (List.mem_cons_of_mem _ hq) e
    apply Nat.mul_le_mul_left
    apply ih _ (fun q hq => disj q (List.mem_cons_of_mem _ hq)) nd
    · intro i hi hf
      obtain ⟨hu,hs,ha⟩ := h _ hi hf.1
      refine ⟨hu,hs,?_⟩
      intro q hq hd
      rcases ha q hq hd with e|e
      · exact .inl e
      exact .inr ((List.mem_cons.mp e).resolve_left (by rintro rfl; exact hf.2 hd))
    exact fun q hq => (List.mem_append.mp hq).elim (ps q) (pq q)

end NDCSGeneral.Q3.Pure
