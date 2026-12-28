import NDCSGeneral.Q3.OnlyFive
import NDCSGeneral.Q3.Cells

namespace NDCSGeneral.Q3.Three
open Sieve DP Classical

def tags5 : List Nat := [1,3,6,5,15,30]

abbrev Digits := Nat → Nat → Int

def live5 (f : Digits) (c : Int) :=
  ∀ k, k = 1 ∨ k = 3 ∨ k = 6 → c%5 ≠ f k 5%5

theorem two_live5 (f : Digits) : ∃ c d, live5 f c ∧ live5 f d ∧ c%5 ≠ d%5 := by
  let L := [f 1 5%5,f 3 5%5,f 6 5%5]
  have find (T : List Int) (lt : T.length < 5) : ∃ c : Int, c%5 ∉ T := by
    apply Classical.byContradiction
    intro no
    have sub : ([0,1,2,3,4] : List Int) ⊆ T := by
      intro k m
      have e : k%5 = k := by simp at m; omega
      exact e ▸ Classical.byContradiction (fun h : k%5 ∉ T => no ⟨k,h⟩)
    have le (A B : List Int) (nd : A.Nodup) (u : A ⊆ B) : A.length ≤ B.length := by
      induction A generalizing B with
      | nil => simp
      | cons x A ih =>
        obtain ⟨nx,nd⟩ := List.nodup_cons.mp nd
        obtain ⟨m,u⟩ := List.cons_subset.mp u
        have z := ih (B.erase x) nd (fun y v =>
          (List.mem_erase_of_ne (show y ≠ x from fun e => nx (e ▸ v))).mpr (u v))
        rw [(List.perm_cons_erase m).length_eq,List.length_cons,List.length_cons]
        omega
    have := le _ _ (by decide) sub
    simp at this; omega
  obtain ⟨c,hc⟩ := find L (by simp [L])
  obtain ⟨d,hd⟩ := find (c%5::L) (by simp [L])
  simp only [List.mem_cons,L,List.not_mem_nil,or_false,not_or] at hc hd
  refine ⟨c,d,?_,?_,Ne.symm hd.1⟩ <;> rintro k (rfl|rfl|rfl) <;> omega

def extra5 (U : Slots) (f : Digits) (c : Int) (k n : Nat) :=
  Outside n ∧ U k (5*n) ∧ f k (5*n)%5 = c%5

def row5 (U : Slots) (f : Digits) (c : Int) (j n : Nat) :=
  if 5 ∣ j then extra5 U f c (j/5) n else Outside n ∧ U j n

def digit5 (f : Digits) (j n : Nat) :=
  if 5 ∣ j then f (j/5) (5*n) else f j n

noncomputable def allocated (U : Slots) (f : Digits) (c : Int) :=
  copies [1,3,6] (extra5 U f c)

variable {U : Slots} {f : Digits} {c d : Int} {M N : Nat}

theorem row5_out {k n : Nat} (h : row5 U f c k n) : Outside n := by
  unfold row5 at h
  split at h <;> exact h.1

theorem row5_sum (ne : c%5 ≠ d%5) (U : Slots) (f : Digits) (n : Nat) :
    allocated U f c n + allocated U f d n ≤ 3 := by
  have e := count_merge (L := [1,3,6]) (U := fun _ => True) (B := fun _ => False)
    (F := fun k => extra5 U f c k n) (G := fun k => extra5 U f d k n)
    (fun _ _ => trivial) (fun _ _ => trivial)
    (fun _ x y => ne (x.2.2.symm.trans y.2.2))
  simpa [allocated,copies,Sieve.count] using e

theorem row5_count (all : ∀ n, repeated U n → 5 ∣ n) (f : Digits) (c : Int) (n : Nat) :
    copies tags5 (row5 U f c) n ≤ 1 + allocated U f c n := by
  let V : Slots := fun k n => Outside n ∧ U k n
  have no : ¬repeated V n := by
    rintro (⟨x,y⟩|⟨x,y⟩|⟨x,y⟩)
    · exact x.1.2 (all _ (.inl ⟨x.2,y.2⟩))
    · exact x.1.2 (all _ (.inr (.inl ⟨x.2,y.2⟩)))
    exact x.1.2 (all _ (.inr (.inr ⟨x.2,y.2⟩)))
  have g := Nat.add_le_add_right (copies_one no) (allocated U f c n)
  have e : copies tags5 (row5 U f c) n = copies [1,3,6] V n + allocated U f c n := by
    have cons (k : Nat) (L : List Nat) (V : Slots) :
        copies (k::L) V n = (if V k n then 1 else 0) + copies L V n := by
      by_cases h : V k n <;> simp [copies,Sieve.count,h,Nat.add_comm]
    simp only [tags5,allocated,cons,row5,V,show ¬5 ∣ 1 by decide,
      show ¬5 ∣ 3 by decide,show ¬5 ∣ 6 by decide,show 5 ∣ 5 by decide,
      show 5 ∣ 15 by decide,show 5 ∣ 30 by decide,↓reduceIte,
      show 5/5=1 by decide,show 15/5=3 by decide,show 30/5=6 by decide]
    simp [copies,Sieve.count,Nat.add_assoc]
    grind
  rw [e]
  exact g

def Bounded5 (M : Nat) (U : Slots) (f : Digits) :=
  (∀ k n, U k n → (k=1 ∨ k=3 ∨ k=6) ∧ n ≤ M ∧ Ordinary n) ∧
  ∀ y : Int, ∃ k n, U k n ∧ InClass (f k n) n y

theorem row5_cover (cov : Bounded5 M U f) (lc : live5 f c) (y : Int) :
    ∃ j u, j ∈ tags5 ∧ u ≤ M ∧ row5 U f c j u ∧ InClass (digit5 f j u) u y := by
  obtain ⟨x,hx,lift⟩ := five_lift M c y
  obtain ⟨k,n,h,hxy⟩ := cov.2 x
  obtain ⟨hk,le,hn⟩ := cov.1 k n h
  by_cases e : 5 ∣ n
  · obtain ⟨u,rfl⟩ := e
    have dv := Nat.dvd_mul_left u 5
    have eq : f k (5*u)%5 = c%5 :=
      Eq.trans (Eq.symm (restrict (Nat.dvd_mul_right 5 u) hxy)) hx
    have ne : u ≠ 1 := by
      intro z; subst u; exact lc k hk eq.symm
    have gt := hn.1
    have ho : Outside u :=
      ⟨⟨by omega,fun a ha => hn.2.1 a (Nat.dvd_trans ha dv),
        fun z => hn.2.2.1 (Nat.dvd_trans z dv),fun z => hn.2.2.2 (Nat.dvd_trans z dv)⟩,
        fun z => absurd (hn.2.1 5 (Nat.mul_dvd_mul_left 5 z)) (by decide)⟩
    have hu : u ≤ M := by omega
    refine ⟨5*k,u,by rcases hk with rfl|rfl|rfl <;> decide,hu,?_⟩
    rw [row5,digit5,if_pos (Nat.dvd_mul_right 5 k),if_pos (Nat.dvd_mul_right 5 k),
      Nat.mul_div_cancel_left _ (by decide : 0 < 5)]
    exact ⟨⟨ho,h,eq⟩,Eq.trans (Eq.symm (lift u hu ho)) (restrict dv hxy)⟩
  have nd : ¬5 ∣ k := by rcases hk with rfl|rfl|rfl <;> decide
  refine ⟨k,n,by simp [tags5]; omega,le,?_⟩
  rw [row5,digit5,if_neg nd,if_neg nd]
  exact ⟨⟨⟨hn,e⟩,h⟩,Eq.trans (Eq.symm (lift n le ⟨hn,e⟩)) hxy⟩

end NDCSGeneral.Q3.Three
