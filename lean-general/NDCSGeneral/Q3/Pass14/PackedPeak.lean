import NDCSGeneral.Q3.Pass14.Pick
namespace NDCSGeneral.Q3.Fourteen
open DP Sieve Three Grid Twenty Pure Tail After Next Eleven
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

variable {L : Deep.Shares} {f g : Rates}

theorem limit_pack (h : ∀ i ∈ L, f i < flag) : pack L f ≤ mask L.length := by
  induction L with
  | nil => exact Nat.le_refl _
  | cons i L ih =>
    rw [pack,List.length_cons,mask]
    exact Nat.add_le_add (Nat.le_of_lt (h _ (by simp)))
      (Nat.mul_le_mul_left _ (ih (fun _ m => h _ (List.mem_cons_of_mem _ m))))

theorem select_pack (h : ∀ i ∈ L, f i < flag) (k : ∀ i ∈ L, g i < flag) :
    selectBits L.length (pack L f) (pack L g) = pack L (fun i => max (f i) (g i)) := by
  induction L with
  | nil => simp [selectBits,bits,mask,pack]
  | cons i L ih =>
    have d := fun j (m : j ∈ L) => k _ (List.mem_cons_of_mem _ m)
    change selectBits (L.length+1) (lane (f i) (pack L f)) (lane (g i) (pack L g)) =
      lane (max (f i) (g i)) _
    rw [select_step (h _ (by simp)) (k _ (by simp)) (limit_pack d),
      ih (fun _ m => h _ (List.mem_cons_of_mem _ m)) d]

theorem pick_pack (h : ∀ i ∈ basis, f i < flag) (k : ∀ i ∈ basis, g i < flag) :
    pick (pack basis f) (pack basis g) = pack basis (fun i => max (f i) (g i)) := by
  have e := select_pack h k
  rw [basis_size] at e
  exact e

theorem empty_pack (S : Deep.Shares) : pack S (fun _ => 0) = 0 := by
  induction S <;> simp_all [pack]

theorem peak_pack (F : Vec → Rates) (h : ∀ X ∈ options false, ∀ i ∈ basis, F X i < flag) :
    packedPeak (fun X => pack basis (F X)) = pack basis (fun i => peak (fun X => F X i)) := by
  have go (V : List Vec) (hv : ∀ X ∈ V, ∀ i ∈ basis, F X i < flag)
      (g : Rates) (hg : ∀ i ∈ basis, g i < flag) :
      (V.map (fun X => pack basis (F X))).foldl pick (pack basis g) =
        pack basis (fun i => (V.map (fun X => F X i)).foldl max (g i)) := by
    induction V generalizing g with
    | nil => rfl
    | cons X V ih =>
      simp only [List.map_cons,List.foldl_cons,pick_pack hg (hv X (by simp))]
      exact ih (fun _ m => hv _ (List.mem_cons_of_mem _ m)) _
        (fun i m => Nat.max_lt.mpr ⟨hg i m,hv X (by simp) i m⟩)
  simpa only [empty_pack] using go _ h (fun _ => 0) (fun _ _ => (by decide : 0 < flag))

theorem sum_digit (h : tally L f < radix-1) : pack L f % (radix-1) = tally L f := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    rw [tally_cons] at h ⊢
    have e : radix % (radix-1) = 1 := by decide
    rw [pack,Nat.add_mod,Nat.mul_mod,e,ih (by omega),Nat.one_mul,
      Nat.mod_eq_of_lt (by omega : tally L f < radix-1),
      Nat.mod_eq_of_lt (by omega : f i < radix-1),Nat.mod_eq_of_lt h]

theorem mul_pack (S : Deep.Shares) (a : Nat) (f : Rates) :
    a * pack S f = pack S (fun i => a * f i) := by
  induction S with
  | nil => simp [pack]
  | cons i S ih => rw [pack,pack,Nat.mul_add,Nat.mul_left_comm a radix,ih]

theorem sub_pack (H : Trials) (f : Trials → Trials → Rates) :
    subsets H (fun T R => pack basis (f T R)) =
      pack basis (fun i => subsets H (fun T R => f T R i)) := by
  induction H generalizing f with
  | nil => rfl
  | cons p H ih =>
    rw [subsets,ih (fun T R => f (p::T) R),ih (fun T R => f T (p::R)),←Factor.pack_sum]
    rfl

end NDCSGeneral.Q3.Fourteen
