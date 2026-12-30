import NDCSGeneral.Q3.Trajectory
import NDCSGeneral.Q3.OffersCheck

namespace NDCSGeneral.Q3.DP
open Sieve Three

theorem walk_next {t : Bool} {b n : Nat} {x y : Wallet} (le : b+n ≤ 262144)
    (h : walk t (primes 5 b) empty4 = x) (step4 : walk t (segment b n) x = y) :
    walk t (primes 5 (b+n)) empty4 = y := by
  rw [primes_strip,strip_segment le,walk_append,h,step4]

theorem walk_checked (t : Bool) :
    let w := walk t (primes 5 4096) empty4
    w.best = tariff t ∧ fits1 w.tr.all = true := by
  have start : walk t (primes 5 0) empty4 = empty4 := by simp [primes,List.range_succ,walk]
  cases t with
  | false =>
    have a := walk_next (by decide) start blockfalse0
    have b := walk_next (by decide) a blockfalse1
    have c := walk_next (by decide) b blockfalse2
    have d := walk_next (by decide) c blockfalse3
    have e := walk_next (by decide) d blockfalse4
    have f := walk_next (by decide) e blockfalse5
    have g := walk_next (by decide) f blockfalse6
    have h := walk_next (by decide) g blockfalse7
    have z := walk_next (by decide) h blockfalse8
    change walk false (primes 5 4096) empty4 = _ at z
    rw [z]; exact finishfalse
  | true =>
    have a := walk_next (by decide) start blocktrue0
    have b := walk_next (by decide) a blocktrue1
    have c := walk_next (by decide) b blocktrue2
    have d := walk_next (by decide) c blocktrue3
    have e := walk_next (by decide) d blocktrue4
    have f := walk_next (by decide) e blocktrue5
    have g := walk_next (by decide) f blocktrue6
    have h := walk_next (by decide) g blocktrue7
    have z := walk_next (by decide) h blocktrue8
    change walk true (primes 5 4096) empty4 = _ at z
    rw [z]; exact finishtrue

theorem promote {P : List Nat} {s : State} {W : Nat} (h : Bounds duo P W lastBin s)
    (e : fits1 s = true) : Bounds duo P W lastBin s1 := by
  simp only [fits1,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at e
  refine ⟨⟨rfl,?_⟩,Nat.le_trans h.bucket (Nat.mul_le_mul_left _ e.1.2),
    Nat.le_trans h.cube (Nat.mul_le_mul_left _ e.2)⟩
  intro j hj
  exact Nat.le_trans (h.law.2 _ hj) (Nat.mul_le_mul_left _ (e.1.1.2 j (by omega)))

theorem ready_empty : Ready [] (primes 5 4096) := by
  have e : primes 5 4096 = segment 0 4096 := by
    have z := primes_strip 0 4096
    rw [strip_segment (by decide),show primes 5 0 = [] by simp [primes,List.range_succ],
      List.nil_append] at z
    exact z
  refine ⟨by simp,by simp,leaf_primes _,by simp,
    List.Pairwise.filter _ List.pairwise_lt_range,?_,?_⟩ <;>
    rw [List.nil_append,e] <;> simp [segment,List.mem_range'] <;> decide +kernel

theorem early_four {U : Slots} {t : Bool} {a b q : Nat} (h : Required U t a b q) :
    let X := primes 5 4096
    scale4*envelope duo (copies [1,3,6] U) X [] ≤ den duo X*tariff t ∧
      Bounds duo X.reverse scale4 lastBin s1 := by
  have e := trajectory (w := empty4) (W := scale4) (k := 0) h ready_empty tracks_seed
    (by simp [Budget,empty4])
  have c := walk_checked t
  simp only [mass,den,Nat.one_mul,Nat.mul_zero,Nat.add_zero,List.append_nil,c.1] at e
  exact ⟨e.1,promote e.2.all c.2⟩

end NDCSGeneral.Q3.DP
