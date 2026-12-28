import NDCSGeneral.Q3.PinFinish
import NDCSGeneral.Q3.ReverseLarge
namespace NDCSGeneral.Q3.Thirteen
open DP Sieve Three Cells Forward Nine Ten Twelve
set_option maxHeartbeats 4000000
variable {s : Family} {b r z : Int} {p q j n : Nat}


def OddList (s : Family) (b r : Int) (n : Nat) := Ordinary n ∧ Slot s b r 3 n
def EvenList (s : Family) (b r : Int) (n : Nat) := Ordinary n ∧ Slot s b r 6 n

theorem local_row (l : LocalData s b) (hr : Row s r) : Good s b r :=
  ⟨l.parity,hr,fun a => l.no6 a.1 (a.2.1 (by decide))⟩

theorem local_none (l : LocalData s b) : NoOne (Tagged s b r 1) :=
  fun p hp t => l.no2p p hp t.2.2.1.1 (t.2.2.1.2.1 (by decide))

theorem no_small (h : OffFive s b) : ¬EvenList s b r 5 :=
  fun x => h.2 x.2.1 (x.2.2.1 (by decide))

theorem from_seven (h : OffFive s b) (hp : Leaf p) (x : EvenList s b r p) : 7 ≤ p := by
  have : p ≠ 5 := by rintro rfl; exact no_small h x
  have := tiers hp
  omega

theorem literal_dom (s : Family) (b r : Int) (n : Nat) :
    mass4 s b r n ≤ lists (Tagged s b r 1) (OddList s b r) (EvenList s b r) n := by
  have a : Tagged s b r 2 n → OddList s b r n ∨ EvenList s b r n := by
    intro x
    exact x.2.imp (fun m => ⟨x.1,m⟩) (fun m => ⟨x.1,m⟩)
  have c : Tagged s b r 3 n → OddList s b r n ∧ EvenList s b r n :=
    fun x => ⟨⟨x.1,x.2.1⟩,⟨x.1,x.2.2.1⟩⟩
  have := tag_limit s b r n
  simp only [lists,indicator,bit] at this ⊢
  grind

theorem literal_drop (l : LocalData s b) (no : ¬∃ p, Pair s b p)
    (hp : Leaf p) (x : EvenList s b r p) (n : Nat) :
    mass4 s b r n ≤ lists (dropOne (OddList s b r) p) (Tagged s b r 1) (EvenList s b r) n := by
  by_cases e : n=p
  · subst n
    have u := pivot_ac (no_third (r := r) no hp) (local_none l _ hp)
    simp only [lists,indicator,bit,if_pos x]
    omega
  simpa only [lists,indicator,dropOne,show (n ≠ p) = True from eq_true e,and_true] using
    reverse_lists (literal_dom s b r) n

theorem reverse_other (cov : Covers s) (good : Good s b r) (hq : Leaf q) (l : 11 ≤ q)
    (u : BelowA s b q) (na : ¬Tagged s b r 1 q) (v : BelowB s b r 5)
    (nc : ¬Tagged s b r 3 5) : False := by
  obtain ⟨M,h⟩ := s.finite
  let n := M+q
  let N := 11+(262133+n)
  have lim : Bound s N := fun i m => Nat.le_trans (h i m) (by unfold N n; omega)
  have m : q ∈ primes 5 N := primes_mem.mpr
    ⟨by unfold N n; omega,hq.1,hq.ordinary.1,hq.2⟩
  rw [first] at m
  have t := (List.mem_cons.mp ((List.mem_cons.mp m).resolve_left (by omega))).resolve_left (by omega)
  obtain ⟨k,kq,k1,cost⟩ := rev_all n q hq l t
  let X := (11::suffix n).erase q
  have a : (q::5::7::X).Perm (primes 5 N) := by
    rw [first]
    exact (List.Perm.swap _ _ _).trans
      (((List.Perm.swap _ _ _).trans ((List.perm_cons_erase t).symm.cons 7)).cons 5)
  have val : valid (plan false) (7::X) := fun i g => plan_valid false n i
    (a.mem_iff.mp (List.mem_cons_of_mem q (List.mem_cons_of_mem 5 g)))
  have low := only_base na (no_leaf_b v hq (by omega) leaf5)
  exact Ten.split_price cov good lim a val hq leaf5 (by omega) k1 (by decide) (by decide)
    (by decide) ⟨by omega,pivot_ac nc (no_leaf_a u hq (by omega) leaf5),four _ _ _ _,
    fun _ x y => low_pair u v x y,by simp,two_b v,three_a u,four _ _ _⟩ cost

end NDCSGeneral.Q3.Thirteen
