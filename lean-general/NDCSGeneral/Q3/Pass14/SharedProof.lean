import NDCSGeneral.Q3.Pass14.PackedBlock
import NDCSGeneral.Q3.Dismiss
namespace NDCSGeneral.Q3.Fourteen
open DP Sieve Three Grid Twenty Pure Tail After Next Eleven
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

variable {r u v w : Vec} {B : Choice} {P : Prices} {J : Choice}

theorem subset_eq (H : Trials) (f g c : PairTest) (l : subsets H c < flag)
    (h : ∀ T R, H.Perm (T++R) → c T R < flag → f T R = g T R) :
    subsets H f = subsets H g := by
  induction H generalizing f g c with
  | nil => exact h [] [] (.refl _) l
  | cons p H ih =>
    rw [subsets] at l
    rw [subsets,subsets]
    congr 1
    · exact ih _ _ (fun T R => c (p::T) R) (Nat.lt_of_le_of_lt (Nat.le_add_right ..) l)
        (fun T R m => h _ _ (m.cons p))
    exact ih _ _ (fun T R => c T (p::R)) (Nat.lt_of_le_of_lt (Nat.le_add_left ..) l)
      (fun T R m => h _ _ ((m.cons p).trans List.perm_middle.symm))

theorem length4 {T R : Trials} (m : first.reverse.Perm (T++R)) : T.length+R.length ≤ 4 := by
  rw [←List.length_append,←m.length_eq]; exact Nat.le_refl _

def chargeLaw (r u v w : Vec) (B : Choice) (i : Share) :=
  subsets first.reverse (fun T R => rowMax r u v w B T R i)

theorem fast_eq14 (v : Vec) (ok : safe r u w B) :
    billFast r u w B v = tally basis (chargeLaw r u v w B) := by
  have h := subset_eq first.reverse (fun T R => fastMax r u w B T R v)
    (fun T R => pack basis (rowMax r u v w B T R)) (maxCost r u w B)
    (Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by decide : 0 < 707)) ok)
    (fun _ _ m => fast_pack r u v w B (length4 m))
  unfold billFast
  rw [h,sub_pack]
  apply sum_digit
  have e := tally_le (L := basis) (f := chargeLaw r u v w B)
    (g := fun _ => subsets first.reverse (maxCost r u w B))
    (fun _ m => subsets_mono _ (fun _ _ p => row_bound r u v w B (length4 p) m))
  rw [tally_const,basis_size] at e
  exact Nat.lt_trans (Nat.lt_of_le_of_lt e ok) (by decide)

theorem budget14 (ok : safe r u w B)
    (h : inequality r J w B Stream.chart0 10 4977) (a : J 11 = u) (b : J 77 = v) :
    3*Eleven.scale * targetAt r u v w B ≤
      billFast r u w B v + Eleven.scale * (3 * earlyCost r w J B) := by
  have one (i : Share) :
      3*Eleven.scale * (i.2 * invoice r J w B (Deep.mixture i.1)) ≤
      weight * weight * chargeLaw r u v w B i := by
    unfold invoice groupPrice chargeLaw
    rw [a,b,←Nat.mul_assoc, Nat.mul_assoc 3 Eleven.scale i.2,←subsets_mul,←subsets_mul]
    exact subsets_mono _ (fun _ _ m => later_single r u v w B (length4 m) i)
  have q := tally_le (L := basis) (fun i _ => one i)
  rw [tally_mul,tally_mul,←fast_eq14 v ok] at q
  have d := Nat.le_trans (Nat.mul_le_mul_left (3*Eleven.scale) (required h)) q
  rw [Nat.mul_left_comm] at d
  have l := Nat.le_of_mul_le_mul_left d (by decide : 0 < weight*weight)
  rw [needed,a,b,Nat.mul_sub] at l
  rw [Nat.mul_left_comm Eleven.scale 3,←Nat.mul_assoc 3 Eleven.scale]
  exact Nat.sub_le_iff_le_add.mp l

theorem check_valid {q : Claim} (legal : good B) (ok : safe r u w B)
    (late : P.all (checkLate r u w B)) (m : checkOne r u w B P q) : Claim.killed r q := by
  obtain ⟨l,v,x,⟨a,b,c⟩⟩ := q
  simp only [checkOne,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true] at m
  obtain ⟨rfl,⟨⟨j,k⟩,mem,h,jk⟩⟩ := m
  dsimp only at h jk
  subst j
  have e := List.all_eq_true.mp late _ mem
  simp only [checkLate,beq_iff_eq] at e
  subst k
  rintro y z t hy hz ht pending
  have d := budget14 ok (pending.2.2.2.2.2.2.2 w B legal) (u := l) (v := v) rfl rfl
  have high := Nat.le_trans (Nat.mul_le_mul_left 3 (early_bound r l v w B x hy hz ht))
    (early_total r l v w B x a b c)
  exact Nat.not_le_of_gt jk (Nat.le_trans d
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ high) _))

theorem batch_paid {D : List Claim} (legal : good B) (ok : safe r u w B)
    (late : P.all (checkLate r u w B)) (early : D.all (checkOne r u w B P)) : Settled r D :=
  fun _ m => check_valid legal ok late (List.all_eq_true.mp early _ m)

end NDCSGeneral.Q3.Fourteen
