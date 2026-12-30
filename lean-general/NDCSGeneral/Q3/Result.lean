import NDCSGeneral.Q3.Centre

namespace NDCSGeneral.Q3.Three
open DP

variable {N : Nat} {U : Slots} {a : Nat → Nat → Int}

theorem radial_charge (ho : ∀ k n, U k n → Ordinary n)
    (nr : ∀ p, Leaf p → ¬repeated U p) (arms : star U) (N : Nat) :
    charge [1,3,6] N sched U < Sieve.den sched (primes 5 N) :=
  Nat.lt_of_le_of_lt (charge_envelope ho sched) (radial_exact nr arms N)

theorem singleton_forced (ho : ∀ k n, U k n → Ordinary n)
    (hx : cross U) (low : Sieve.den sched (primes 5 N) ≤ charge [1,3,6] N sched U) :
    ∃ p, Leaf p ∧ repeated U p := by
  apply Classical.byContradiction
  intro none
  have nr : ∀ p, Leaf p → ¬repeated U p := fun p hp hr => none ⟨p,hp,hr⟩
  rcases few_or_star hx with sm | arms
  · exact Nat.not_le_of_gt (sparse_charge ho nr sm _) low
  exact Nat.not_le_of_gt (radial_charge ho nr arms _) low

/-- Original TripleRepeat conclusion when no ordinary singleton has two slots.
Unused out-of-range moduli never have to satisfy an occupancy restriction. -/
theorem no_singleton (cov : ∀ y : Int, ∃ k t, (k = 1 ∨ k = 3 ∨ k = 6) ∧ t ≤ N ∧
    Ordinary t ∧ U k t ∧ InClass (a k t) t y)
    (none : ∀ p, Leaf p → p ≤ N → ¬repeated U p) :
    ∃ t u, Ordinary t ∧ Ordinary u ∧ Nat.gcd t u = 1 ∧
      U 1 t ∧ U 3 t ∧ U 6 t ∧ ((U 1 u ∧ U 3 u) ∨ (U 1 u ∧ U 6 u) ∨ (U 3 u ∧ U 6 u)) := by
  let V := restrictSlots U N
  have ho : ∀ k n, V k n → Ordinary n := fun _ _ h => h.2.2.1
  have low : Sieve.den sched (primes 5 N) ≤ charge [1,3,6] N sched V := by
    apply charge_lower a (primes_valid _) ho
    intro y
    obtain ⟨k,n,hk,hn,h,u,e⟩ := cov y
    exact ⟨k,n,by simpa using hk,hn,⟨hk,hn,h,u⟩,e⟩
  have drop (n : Nat) (hr : repeated V n) : n ≤ N ∧ Ordinary n ∧ repeated U n := by
    rcases hr with ⟨x,y⟩|⟨x,y⟩|⟨x,y⟩
    · exact ⟨x.2.1,x.2.2.1,.inl ⟨x.2.2.2,y.2.2.2⟩⟩
    · exact ⟨x.2.1,x.2.2.1,.inr (.inl ⟨x.2.2.2,y.2.2.2⟩)⟩
    exact ⟨x.2.1,x.2.2.1,.inr (.inr ⟨x.2.2.2,y.2.2.2⟩)⟩
  apply Classical.byContradiction
  intro fail
  have hx : cross V := by
    intro t u ht hu gcd
    exact fail ⟨t,u,ho _ _ ht.1,(drop u hu).2.1,gcd,ht.1.2.2.2,ht.2.1.2.2.2,
      ht.2.2.2.2.2,(drop u hu).2.2⟩
  obtain ⟨p,hp,hr⟩ := singleton_forced ho hx low
  exact none p hp (drop p hr).1 (drop p hr).2.2

/-- The two surviving branches of Three.classify. -/
inductive Remaining (U : Slots) : Prop where
  | centre (p : Nat) (hp : Leaf p) (lt : p < 43) (ht : triple U p)
      (through : ∀ n, repeated U n → p ∣ n)
  | marked (p : Nat) (hp : Leaf p) (hr : repeated U p)
      (none : ∀ q, Leaf q → ¬triple U q)
      (compulsory : ∀ q n, Leaf q → repeated U q → triple U n → q ∣ n)

theorem remaining_obstruction (fail : ¬TripleRepeat) :
    ∃ (M : Nat) (V : Slots) (f : Nat → Nat → Int),
      (∀ k n, V k n → (k = 1 ∨ k = 3 ∨ k = 6) ∧ n ≤ M ∧ Ordinary n) ∧
      (∀ y : Int, ∃ k n, V k n ∧ InClass (f k n) n y) ∧ cross V ∧ Remaining V ∧
      ∀ N, M ≤ N → ∀ τ, Sieve.valid τ (primes 5 N) →
        Sieve.den τ (primes 5 N) ≤ charge [1,3,6] N τ V := by
  obtain ⟨M,V,f,ho,hc,hx,shape,low⟩ := obstruction fail
  refine ⟨M,V,f,ho,hc,hx,?_,low⟩
  obtain ⟨p,hp,hr⟩ := singleton_forced (fun k n h => (ho k n h).2.2) hx
    (low M (Nat.le_refl _) sched (primes_valid M))
  cases shape with
  | centre q h t g =>
    refine .centre q h ?_ t g
    apply Nat.lt_of_not_ge
    intro large
    have e := charge_envelope (tags := [1,3,6]) (N := M) (U := V)
      (fun k n z => (ho k n z).2.2) sched
    exact Nat.not_le_of_gt (centre_exact h large g M)
      (Nat.le_trans (low M (Nat.le_refl _) sched (primes_valid M)) e)
  | marked q h r n g => exact .marked q h r n g
  | sparse n _ | radial n _ => exact False.elim (n p hp hr)

end NDCSGeneral.Q3.Three
