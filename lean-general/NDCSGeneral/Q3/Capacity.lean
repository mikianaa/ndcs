import NDCSGeneral.Q3.Coordinates

namespace NDCSGeneral.Q3
open Classical

/-- Sum of multiplicities over all subsets of the successful coordinates.
The initial multiplier is the pivot prime. -/
def capacity (w : Nat → Nat) : List Nat → Nat → Nat
  | [], d => w d
  | q::S, d => capacity w S d + capacity w S (d*q)

noncomputable def copies (tags : List Nat) (U : Nat → Nat → Prop) (n : Nat) :=
  Sieve.count tags (fun k => U k n)

/-- The two branches add the current pivot to the earlier successes
or leave the successful list unchanged. -/
def envelope (τ w : Nat → Nat) : List Nat → List Nat → Nat
  | [], _ => 0
  | p::qs, S => (2*capacity w S p - τ p)*Sieve.den τ qs +
    2*envelope τ w qs (p::S) + (2*p - τ p - 2)*envelope τ w qs S

variable {N p q d : Nat} {tags S qs : List Nat} {U : Nat → Nat → Prop}

theorem fixed_count (n : Nat) :
    Sieve.count (entries tags N) (fun i => U i.1 i.2 ∧ i.2 = n) ≤ copies tags U n := by
  have single (k : Nat) (l : List Nat) (nd : l.Nodup) :
      Sieve.count (l.map (Prod.mk k)) (fun i => U i.1 i.2 ∧ i.2 = n) ≤
      if U k n then 1 else 0 := by
    induction l with
    | nil => exact Nat.zero_le _
    | cons a l ih =>
      obtain ⟨na,nd⟩ := List.nodup_cons.mp nd
      specialize ih nd
      by_cases eq : a = n
      · subst a
        have zero : Sieve.count (l.map (Prod.mk k)) (fun i => U i.1 i.2 ∧ i.2 = n) = 0 := by
          unfold Sieve.count
          rw [List.filter_eq_nil_iff.mpr]
          · rfl
          intro i hi
          obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
          simp [show x ≠ n by rintro rfl; contradiction]
        by_cases h : U k n <;> simp [Sieve.count,h] at zero ⊢ <;> omega
      simpa [Sieve.count,eq] using ih
  induction tags with
  | nil => exact Nat.le_refl _
  | cons k tags ih =>
    have h := single k _ (List.nodup_range (n := N+1))
    by_cases hk : U k n <;> simp only [entries,List.flatMap_cons,Sieve.count,
      List.filter_append,List.length_append,copies,List.filter_cons,decide_eq_true_eq] at * <;>
      simp only [hk, ↓reduceIte,List.length_cons] at h ih ⊢ <;> omega

def eligible (p : Nat) (S : List Nat) (n : Nat) :=
  Sqfree n ∧ p ∣ n ∧ ∀ q, Atom q → q ∣ n → q = p ∨ q ∈ S

theorem stage_count {F : Nat × Nat → Prop} (prime : Atom p) (np : p ∉ S)
    (pr : ∀ q ∈ S, Atom q)
    (h : ∀ i, F i → U i.1 i.2 ∧ ∃ n, i.2 = d*n ∧ eligible p S n) :
    Sieve.count (entries tags N) F ≤ capacity (copies tags U) S (d*p) := by
  induction S generalizing F d with
  | nil =>
    apply Nat.le_trans _ (fixed_count (U := U) (tags := tags) (N := N) (d*p))
    apply Sieve.count_mono
    intro i hi
    obtain ⟨hu,n,eq,hs,hd,hp⟩ := h i hi
    have hn : n ∣ p := support_dvd hs fun q hq hqn => by
      have e := (hp q hq hqn).resolve_right (by simp)
      rw [e]; exact Nat.dvd_refl _
    exact ⟨hu,eq.trans (congrArg (Nat.mul d) (Nat.dvd_antisymm hn hd))⟩
  | cons q S ih =>
    simp only [List.mem_cons,not_or] at np
    have hq := pr q (by simp)
    have ps : ∀ a ∈ S, Atom a := fun a ha => pr a (List.mem_cons_of_mem q ha)
    let R (i : Nat × Nat) := ∃ n, i.2 = d*n ∧ eligible p (q::S) n ∧ q ∣ n
    let G := fun i => F i ∧ ¬R i
    let H := fun i => F i ∧ R i
    have split : Sieve.count (entries tags N) F ≤
        Sieve.count (entries tags N) G + Sieve.count (entries tags N) H := by
      generalize entries tags N = L
      induction L with
      | nil => exact Nat.le_refl _
      | cons i l ind =>
        by_cases f : F i <;> by_cases r : R i <;>
          simp [Sieve.count,G,H,f,r] at ind ⊢ <;> omega
    rw [capacity,show d*p*q = d*q*p by grind]
    apply Nat.le_trans split
    apply Nat.add_le_add
    · apply ih np.2 ps
      intro i hi
      obtain ⟨hu,n,eq,hn⟩ := h i hi.1
      refine ⟨hu,n,eq,hn.1,hn.2.1,?_⟩
      intro a ha hd
      rcases hn.2.2 a ha hd with e|e
      · exact .inl e
      rcases List.mem_cons.mp e with rfl|e
      · exact False.elim (hi.2 ⟨n,eq,hn,hd⟩)
      exact .inr e
    apply ih np.2 ps
    intro i hi
    obtain ⟨n,eq,hn,v,rfl⟩ := hi.2
    have dv := Nat.dvd_mul_left v q
    have g : Nat.gcd p q = 1 := by
      rw [Nat.gcd_comm]
      apply hq.coprime
      intro hd
      exact np.1 ((prime.2 q hd).resolve_left (Nat.ne_of_gt hq.1)).symm
    have dp := Nat.gcd_eq_left hn.2.1
    rw [Nat.gcd_mul_right_right_of_gcd_eq_one g] at dp
    refine ⟨(h i hi.1).1,v,by rw [eq,Nat.mul_assoc],fun a ha =>
      hn.1 a (Nat.dvd_trans ha dv),Nat.gcd_eq_left_iff_dvd.mp dp,?_⟩
    intro a ha hd
    rcases hn.2.2 a ha (Nat.dvd_trans hd dv) with e|e
    · exact .inl e
    rcases List.mem_cons.mp e with rfl|e
    · exact False.elim (Nat.ne_of_gt hq.1 (hn.1 _ (Nat.mul_dvd_mul_left _ hd)))
    exact .inr e


theorem count_local {α : Type} {L : List α} (F G : α → Prop)
    (h : ∀ i ∈ L, F i → G i) : Sieve.count L F ≤ Sieve.count L G := by
  induction L with
  | nil => exact Nat.le_refl _
  | cons i l ih =>
    specialize ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    by_cases f : F i
    · simpa [Sieve.count,f,h i (by simp) f] using ih
    by_cases g : G i <;> simp [Sieve.count,f,g] at ih ⊢ <;> omega

theorem price_envelope {F : Nat × Nat → Prop} (τ : Nat → Nat)
    (pr : ∀ q ∈ S ++ qs, Atom q)
    (disj : ∀ q ∈ qs, q ∉ S) (nd : qs.Nodup)
    (h : ∀ i ∈ entries tags N, F i → U i.1 i.2 ∧ Sqfree i.2 ∧
      ∀ q, Atom q → q ∣ i.2 → q ∈ S ∨ q ∈ qs) :
    Sieve.price (entries tags N) requires τ qs F ≤ envelope τ (copies tags U) qs S := by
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
    simp only [Sieve.price,envelope]
    apply Nat.add_le_add
    · apply Nat.add_le_add
      · exact Nat.mul_le_mul_right _ (Nat.sub_le_sub_right (Nat.mul_le_mul_left 2 stage) _)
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

theorem charge_envelope (ho : ∀ k n, U k n → Ordinary n) (τ : Nat → Nat) :
    charge tags N τ U ≤ envelope τ (copies tags U) (primes 5 N) [] := by
  apply price_envelope τ _ (by simp) (primes_nodup _ _)
  · rintro ⟨k,n⟩ hi hu
    have hn := ho k n hu
    refine ⟨hu,hn.2.1,?_⟩
    intro q hq hd
    have le := Nat.le_trans (Nat.le_of_dvd (Nat.lt_trans Nat.zero_lt_one hn.1) hd)
      (entries_mem.mp hi).2
    exact .inr (primes_mem.mpr ⟨le,(hq.leaf hn hd).1,hq⟩)
  simpa using (show ∀ q ∈ primes 5 N, Atom q from fun _ h => (primes_mem.mp h).2.2)

theorem capacity_limit {w : Nat → Nat} {m : Nat} (h : ∀ n, w n ≤ m) (S : List Nat) (d : Nat) :
    capacity w S d ≤ m*2^S.length := by
  induction S generalizing d with
  | nil => simpa [capacity] using h d
  | cons q S ih =>
    rw [capacity,List.length_cons,Nat.pow_succ,← Nat.mul_assoc,Nat.mul_two]
    exact Nat.add_le_add (ih _) (ih _)

end NDCSGeneral.Q3
