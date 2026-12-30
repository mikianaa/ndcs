import NDCSGeneral.Q3.CellCut
import NDCSGeneral.Q3.OneCost

namespace NDCSGeneral.Q3.Cells
open DP Sieve Three
variable {s : Family} {b r : Int} {p q d : Nat} {S P : List Nat}

theorem through_extra (cl : Clean s) (hq : Leaf q) (e : Extra s b r q) (nd : ¬q ∣ d) :
    more s b r d = 0 ∧ pool s r d = 2 := by
  have off : ¬ Extra s b r d := fun a => nd (hq.dvd_of_gcd (bb cl e.1.1 e.2 a.2))
  have h (b' : Int) (a : Slot s b' r 3 (5*d) ∨ Slot s b' r 6 (5*d)) : False := by
    have k : Slot s b' r 3 q := ⟨e.2.1,fun _ => by omega,e.2.2.2⟩
    exact nd (hq.dvd_of_gcd (row_meets cl k e.1 a))
  have a : ¬ (s.mem (15*d) ∧ s.a (15*d)%3=r%3) := by
    intro u
    apply h b
    left
    unfold Slot
    rw [show 3*(5*d)=15*d by omega]
    exact ⟨u.1,fun _ => by omega,fun _ => u.2⟩
  have l : ¬ (s.mem (30*d) ∧ s.a (30*d)%3=r%3) := by
    intro u
    apply h (s.a (30*d))
    right
    unfold Slot
    rw [show 6*(5*d)=30*d by omega]
    exact ⟨u.1,fun _ => rfl,fun _ => u.2⟩
  simp [more,pool,bit,off,a,l]

theorem through_caps (cl : Clean s) (hq : Leaf q) (e : Extra s b r q)
    (ns : S.Nodup) (ps : ∀ j ∈ S, Leaf j) (d : Nat) :
    2*capacity (more s b r) S d ≤ chance q d S * 2^S.length ∧
    capacity (pool s r) S d ≤ (2+chance q d S) * 2^S.length := by
  induction S generalizing d with
  | nil =>
    by_cases nd : q ∣ d
    · have := bit_le (Extra s b r d)
      have := pool_lim s r d
      simp [capacity,chance,nd,more]; omega
    obtain ⟨a,k⟩ := through_extra cl hq e nd
    simp [capacity,chance,nd,a,k]
  | cons j S ih =>
    obtain ⟨nj,ns⟩ := List.nodup_cons.mp ns
    have h : chance q d S + chance q (d*j) S = 2 * chance q d (j::S) := by
      by_cases he : q=j
      · subst j; exact chance_self nj d
      obtain ⟨a,c⟩ := chance_other (d := d) (S := S) hq (ps j (by simp)) he
      rw [a,c,Nat.two_mul]
    have hh := congrArg (fun n => n*2^S.length) h
    specialize ih ns (fun t m => ps t (List.mem_cons_of_mem _ m))
    obtain ⟨a,c⟩ := ih d
    obtain ⟨l,u⟩ := ih (d*j)
    simp only [capacity,List.length_cons,Nat.pow_succ]
    grind

def charged (p q : Nat) (S : List Nat) :=
  let n := 2^S.length
  let h := if q ∈ S then 3 else 2
  2*(h*n-schedule p) + (3*(h*n)-schedule p)

theorem row_charge (cl : Clean s) (hq : Leaf q) (e : Extra s b r q)
    (ns : S.Nodup) (ps : ∀ j ∈ S, Leaf j) (hp : Leaf p) :
    row s b r 2 p S ≤ charged p q S + if p=q then 10*2^S.length else 0 := by
  obtain ⟨a,c⟩ := through_caps cl hq e ns ps p
  have := chance_le q p S
  by_cases h : p=q
  · subst p
    simp only [chance,Nat.dvd_refl,if_true] at a c
    simp only [row,charged,if_true]
    split <;> omega
  have nd : ¬q ∣ p := fun d => h (leaf_eq hq hp d).symm
  simp only [row,charged,if_neg h,chance,if_neg nd] at a c ⊢
  by_cases m : q ∈ S <;> simp only [m,↓reduceIte] at a c ⊢ <;> omega

theorem high_d {p : Nat} (l : 3000 ≤ p) : 2000 ≤ 2*p-schedule p := by
  by_cases hi : 262144 < p
  · rw [schedule,if_pos hi]; exact (late_d (by omega)).2
  rw [schedule,if_neg hi]
  have no (t : Nat) (le : t ≤ 3000) : ¬p<t := by omega
  simp only [no 11 (by decide), no 17 (by decide), no 23 (by decide), no 29 (by decide), no 41 (by decide), no 53 (by decide), no 59 (by decide), no 79 (by decide), no 97 (by decide), no 103 (by decide), no 107 (by decide), no 149 (by decide), no 179 (by decide), no 193 (by decide), no 197 (by decide), no 277 (by decide), no 331 (by decide), no 359 (by decide), no 367 (by decide), no 509 (by decide), no 607 (by decide), no 659 (by decide), no 673 (by decide), no 929 (by decide), no 1087 (by decide), no 1171 (by decide), no 1187 (by decide), no 1579 (by decide), no 3000 (by decide),↓reduceIte]
  omega

theorem seven_min {p : Nat} (hp : Leaf p) (l : 7 ≤ p) :
    2*7-schedule 7 ≤ 2*p-schedule p := by
  rw [show 2*7-schedule 7=12 by decide]
  by_cases h : 3000 ≤ p
  · exact Nat.le_trans (by decide) (high_d h)
  have ok : (segment 5 2995).all (fun n => decide (12 ≤ 2*n-schedule n)) = true := by decide +kernel
  rw [←strip_segment (by decide : 5+2995 ≤ 262144),List.all_eq_true] at ok
  exact of_decide_eq_true (ok p (strip_mem.mpr ⟨by omega,by omega,hp.1,hp.ordinary.1,hp.2⟩))

theorem charged_perm (p q : Nat) (X Y : List Nat) (h : X.Perm Y) :
    charged p q X = charged p q Y := by simp only [charged,h.mem_iff,h.length_eq]

theorem prefer_seven (nd : P.Nodup) (m : 7 ∈ P) (hq : Leaf q) (l : 7 ≤ q) (p : Nat) :
    mass schedule P (charged p q) ≤ mass schedule P (charged p 7) := by
  by_cases eq : 7=q
  · subst q; exact Nat.le_refl _
  by_cases present : q ∈ P
  · apply swap_groups nd m present eq (seven_min hq l) (charged_perm p q) (charged_perm p 7)
    intro S a b
    simp [charged,a,b,eq,Ne.symm eq]
    omega
  apply mono
  intro S hs
  have n : q ∉ S := fun e => present (hs.subset e)
  simp only [charged,if_neg n]
  split <;> omega

end NDCSGeneral.Q3.Cells
