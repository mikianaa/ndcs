import NDCSGeneral.Q3.Tenths

namespace NDCSGeneral.Q3.Pure
open DP Three Sieve

variable {F : Active} {d : Digits} {r m v n : Nat} {A : List Nat} {B : Nat → List Nat}
  {L : List Label} {s : Family} {b c z : Int}

theorem start11 (n : Nat) : primes 7 (11+n) = 7::11::strip 11 n := by
  have e : strip 7 4 = [11] := by rw [strip_segment (by decide)]; decide +kernel
  rw [show 11+n=7+(4+n) by omega,seven_grid,strip_add,e]; rfl

theorem divides77 {u : Nat} (ho : Outside u) (le : u ≤ 11+n)
    (nt : ∀ p ∈ strip 11 n, ¬p ∣ u) : u = 7 ∨ u = 11 ∨ u = 77 := by
  have dv : u ∣ 77 := by
    apply support_dvd ho.1.2.1
    intro p hp hd
    have e := row5_support le ho hp hd
    rw [start11] at e
    simp only [List.mem_cons] at e
    rcases e with rfl|rfl|e
    · decide
    · decide
    exact (nt p e hd).elim
  have tab : ∀ i ∈ List.range 78, 1 < i → i ∣ 77 → i = 7 ∨ i = 11 ∨ i = 77 := by decide +kernel
  exact tab u (List.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) dv))) ho.1.1 dv

theorem tail_grid (g : Kept F d L r m v A B)
    (h : grid L requires d (primes 7 (11+n)) F)
    (ho : ∀ i ∈ L, F i → Outside i.2 ∧ i.2 ≤ 11+n)
    {a t : Nat} (ha : a ∈ A) (ht : t ∈ B a) :
    grid L requires d (strip 11 n) (atDigit (atDigit F d 7 a) d 11 t) := by
  rw [start11] at h
  intro x
  obtain ⟨i,hi,hf,_,e⟩ := h (fun p => if p=7 then a else if p=11 then t else x p)
  have da (k : 7 ∣ i.2) : d i 7 = a := by
    simpa [Nat.mod_eq_of_lt (g.seven a ha).1] using e 7 (by simp) k
  have dt (k : 11 ∣ i.2) : d i 11 = t := by
    simpa [Nat.mod_eq_of_lt (g.eleven a ha t ht).1] using e 11 (by simp) k
  refine ⟨i,hi,⟨⟨hf,da⟩,dt⟩,?_,?_⟩
  · apply Classical.byContradiction
    intro no
    obtain ⟨out,le⟩ := ho i hi hf
    rcases divides77 out le (fun p m k => no ⟨p,m,k⟩) with j|j|j
    · exact (g.seven a ha).2 i hi hf j (da (by rw [j]; decide))
    · exact (g.eleven a ha t ht).2 i hi hf (.inl j) (dt (by rw [j]; decide))
    exact (g.eleven a ha t ht).2 i hi hf (.inr ⟨j,da (by rw [j]; decide)⟩)
      (dt (by rw [j]; decide))
  intro p m k
  have := (strip_mem.mp m).1
  simpa [show p ≠ 7 by omega,show p ≠ 11 by omega] using e p (by simp [m]) k

theorem cover_pool (g : Kept F d L r m v A B) (hr : 2 ≤ r) (hv : v < m)
    (h : grid L requires d (primes 7 (11+n)) F)
    (ho : ∀ i ∈ L, F i → Outside i.2 ∧ i.2 ≤ 11+n)
    {τ : Nat → Nat} (ok : legal τ (strip 11 n)) :
    (r*m-v)*baseDen τ (strip 11 n) ≤ rectangle (fee L requires τ (strip 11 n)) F r m v := by
  apply Nat.le_trans _ (pool_rows (fee_pools ..) g hr hv)
  have eq : r*m-v = tally A (fun a => (B a).length) := by have := g.size2; omega
  rw [eq,Nat.mul_comm,←tally_mul]
  apply tally_le
  intro a ha
  rw [Nat.mul_comm,←tally_const]
  exact tally_le fun t ht => cover_fee L requires τ d (strip_nd ..) ok (tail_grid g h ho ha ht)

def full (s : Family) (b z c : Int) (i : Label) := CellUse s b z c i.1 i.2
def digits (s : Family) (i : Label) := residue (s.a (i.1*i.2))

theorem board_grid (cov : Covers s) (cl : Clean s) (hb : Parity s b) (h : AtFive s b)
    (lim : Bound s (11+n)) (sur : Survives s b z c) :
    grid (entries cellTags (11+n)) requires (digits s) (primes 7 (11+n)) (full s b z c) := by
  apply project_grid (d := Prod.snd) (a := fun i => s.a (i.1*i.2))
  · intro y
    obtain ⟨j,u,hj,hu,hs,hy⟩ := cell_cover cov cl hb h lim sur y
    exact ⟨(j,u),entries_mem.mpr ⟨hj,hu⟩,hs,hy⟩
  intro i hi hs
  obtain ⟨p,hp,hd⟩ := atom_factor hs.1.1.1
  exact ⟨p,row5_support (entries_mem.mp hi).2 hs.1 hp hd,hd⟩

end NDCSGeneral.Q3.Pure
