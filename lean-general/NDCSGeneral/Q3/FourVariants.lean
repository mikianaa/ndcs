import NDCSGeneral.Q3.Sift

namespace NDCSGeneral.Q3.Pure
open DP Sieve Three Grid Cells

variable {τ w : Nat → Nat} {s : Family} {b : Int} {i : Cell} {n M : Nat}

theorem pack_cap (w : Nat → Nat) (S R : Trials) (p : Nat) :
    capacity w (S++R) p = capacity (capacity w R) S p := by
  induction S generalizing p with
  | nil => rfl
  | cons a S ih => simp only [List.cons_append,capacity,ih]

theorem pack_price (τ w : Nat → Nat) (S R X : Trials) :
    envel τ w X (S++R) = envel τ (capacity w R) X S := by
  induction X generalizing S with
  | nil => rfl
  | cons p X ih => rw [envel,envel,pack_cap,←List.cons_append,ih,ih]

theorem envel_mono {v : Nat → Nat} (h : ∀ u, v u ≤ w u) (X S : Trials) :
    envel τ v X S ≤ envel τ w X S := by
  induction X generalizing S with
  | nil => exact Nat.le_refl _
  | cons p X ih =>
    rw [envel,envel]
    exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _
      (Nat.sub_le_sub_right (Nat.mul_le_mul_left _ (capacity_order h S p)) _))
      (Nat.mul_le_mul_left _ (ih _))) (Nat.mul_le_mul_left _ (ih _))

def bill (r m v : Nat) (f : Nat → Nat) (x y z t : Nat) :=
  pool r m v (f x) (f (x+y)) (f (x+z)) (f (x+y+z+t))

def score (r m v : Nat) (τ w : Nat → Nat) (p j u : Nat) :=
  bill r m v (fun x => 10*(2^j*x)-τ p) (w u) (w (u*7)) (w (u*11)) (w (u*77))

theorem sift_pool (r m v : Nat) (τ w : Nat → Nat) (X : Trials) :
    pool r m v (sift τ (rates τ (capacity w [])) X 0 1)
      (sift τ (rates τ (capacity w [7])) X 0 1)
      (sift τ (rates τ (capacity w [11])) X 0 1)
      (sift τ (rates τ (capacity w [7,11])) X 0 1) =
      sift τ (score r m v τ w) X 0 1 := by
  have add (A B : Score) (a b : Nat) := sift_linear (τ := τ) A B a b X 0 1
  unfold pool
  have step (A B : Score) (k : Nat) : sift τ A X 0 1 + k*sift τ B X 0 1 =
      sift τ (fun p j u => A p j u+k*B p j u) X 0 1 := by
    simpa only [Nat.one_mul] using (add A B 1 k).symm
  rw [←add,step]
  have plus (A B : Score) : sift τ A X 0 1 + sift τ B X 0 1 =
      sift τ (fun p j u => A p j u+B p j u) X 0 1 := by
    simpa only [Nat.one_mul] using (add A B 1 1).symm
  rw [plus]
  congr 1
  funext p j u
  simp only [score,bill,pool,rates,capacity,Nat.mul_assoc]
  rw [show 7*11=77 by decide,show w u+w (u*11)+(w (u*7)+w (u*77)) =
    w u+w (u*7)+w (u*11)+w (u*77) by omega]

def Need (r : Nat) (w : Nat → Nat) (M : Nat) :=
  let m := 11-w 11
  let v := w 77
  ∀ n, M ≤ 11+n → ∀ τ, legal τ (strip 11 n) →
    (r*m-v)*baseDen τ (strip 11 n) ≤ sift τ (score r m v τ w) (strip 11 n) 0 1


theorem variants_grid {V : Nat → Nat → Prop} {r m v : Nat} {A : List Nat} {B : Nat → List Nat}
    (hr : 2 ≤ r) (hv : v < m) (g : Kept (fun j => V j.1 j.2) (digits s)
      (entries cellTags (11+n)) r m v A B)
    (gd : grid (entries cellTags (11+n)) requires (digits s) (primes 7 (11+n)) (fun j => V j.1 j.2))
    (ho : ∀ j u, V j u → Outside u)
    (cap : ∀ u, copies cellTags V u ≤ w u)
    (ok : legal τ (strip 11 n)) :
    (r*m-v)*baseDen τ (strip 11 n) ≤ sift τ (score r m v τ w) (strip 11 n) 0 1 := by
  let L := entries cellTags (11+n)
  let F := fun j : Label => V j.1 j.2
  have low := cover_pool g hr hv gd (fun _ hi hi' => ⟨ho _ _ hi',(entries_mem.mp hi).2⟩) ok
  let P := fee L requires τ (strip 11 n)
  have up (R : Trials) (G : Active) (sub : R ⊆ [7,11]) (inc : ∀ j, G j → F j)
      (a : ∀ j, G j → 7 ∣ j.2 → 7 ∈ R) (t : ∀ j, G j → 11 ∣ j.2 → 11 ∈ R) :
      P G ≤ sift τ (rates τ (capacity w R)) (strip 11 n) 0 1 := by
    have ini : P G ≤ envel τ (copies cellTags V) (strip 11 n) R := by
      apply fee_envel τ _ _ (strip_nd ..)
      · intro j hj u
        have f := inc j u
        refine ⟨f,(ho _ _ f).1.2.1,?_⟩
        intro p hp hd
        have e := row5_support (entries_mem.mp hj).2 (ho _ _ f) hp hd
        rw [start11] at e
        simp only [List.mem_cons] at e
        rcases e with rfl|rfl|e
        · exact .inl (a j u hd)
        · exact .inl (t j u hd)
        exact .inr e
      · intro p hp
        suffices e : p ∈ primes 7 (11+n) from (primes_mem.mp e).2.2
        rw [start11]
        exact List.mem_append.mp hp |>.elim (fun z => List.mem_append_left (strip 11 n) (sub z))
          (fun z => List.mem_append_right [7,11] z)
      intro p hp hm
      have e := sub hm
      have := (strip_mem.mp hp).1
      simp at e; omega
    apply Nat.le_trans ini
    apply Nat.le_trans (envel_mono cap _ _)
    have e := pack_price τ w [] R (strip 11 n)
    rw [List.nil_append] at e
    rw [e]
    exact sift_initial .. 
  apply Nat.le_trans low
  rw [←sift_pool]
  exact pool_mono _ _ _
    (up [] _ (by simp) (fun _ z => z.1.1) (fun _ z k => (z.2 k).elim) (fun _ z k => (z.1.2 k).elim))
    (up [7] _ (by simp) (fun _ z => z.1) (by simp) (fun _ z k => (z.2 k).elim))
    (up [11] _ (by simp) (fun _ z => z.1) (fun _ z k => (z.2 k).elim) (by simp))
    (up [7,11] F (by simp) (fun _ z => z) (by simp) (by simp))

theorem need_cell (cov : Covers s) (cl : Clean s) (hb : Parity s b) (h : AtFive s b)
    (sur : Survives s b i.row i.col) (lim : Bound s M)
    (cap : ∀ u, copies cellTags (CellUse s b i.row i.col) u ≤ w u)
    (small : ∀ u, w u ≤ 5) {r : Nat} (hr : 2 ≤ r)
    (loss : copies cellTags (CellUse s b i.row i.col) 7 + r ≤ 7) : Need r w M := by
  unfold Need
  intro m v n le τ ok
  have hv : v < m := by have := small 11; have := small 77; unfold v m; omega
  let F := full s b i.row i.col
  let L := entries cellTags (11+n)
  have cnt (u) : Sieve.count L (fun j => F j ∧ j.2 = u) ≤ w u :=
    Nat.le_trans (fixed_count (N := 11+n) (U := CellUse s b i.row i.col) (tags := cellTags) u) (cap u)
  obtain ⟨A,B,g⟩ := retain (F := F) (L := L) (r := r) (m := m) (v := v) (digits s) (by omega) hv
    (Nat.le_trans (Nat.add_le_add_right (fixed_count (N := 11+n) (U := CellUse s b i.row i.col) (tags := cellTags) 7) r) loss)
    (by apply Nat.le_trans (Nat.add_le_add_right (cnt 11) m); have := small 11; unfold m; omega) (cnt 77)
  have bound : Bound s (11+n) := fun j hj => Nat.le_trans (lim j hj) le
  exact variants_grid (V := CellUse s b i.row i.col) hr hv g
    (board_grid cov cl hb h bound sur) (fun _ _ f => f.1) cap ok

end NDCSGeneral.Q3.Pure
