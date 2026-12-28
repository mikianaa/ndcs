import NDCSGeneral.Q3.NextTest
import NDCSGeneral.Q3.FurtherJoin
import NDCSGeneral.Q3.NextBranch

namespace NDCSGeneral.Q3.Next
open DP Sieve Three Grid Tail
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000

def result := Blocked.flat Further.bank383

theorem scanned : scan route Deep.seed = result := by
  rw [split_route,link,old_prefix Deep.route Deep.seed (fun _ t => (strip_mem.mp t).2.1),Deep.scanned]
  unfold Deep.result
  rw [following _ _ (fun _ h => ⟨(strip_mem.mp h).1,(strip_mem.mp h).2.1⟩),Further.full_scan]
  rfl

def Priced (X : Trials) (c z : Nat) :=
  weight * thin policy (scaled policy (fun _ => c)) X 0 1 ≤ z * den policy X

theorem start (m c z : Nat) (l : c ≤ 320)
    (ok : weight*value result.bins (Nine.samples320 c)+tailRate*c^3*result.st.cube ≤ weight*z) :
    Priced (route++strip 1048576 m) c z := by
  have len : (Nine.samples320 c).length = 320 := by simp [Nine.samples320]
  have rd (k : Nat) : read (Nine.samples320 c) k = c-k := by
    by_cases a : k < 320
    · simp [DP.read,Nine.samples320,a]
    rw [Deep.above len (by omega),Nat.sub_eq_zero_of_le (by omega)]
  have f : Fits [(c,1)] (Nine.samples320 c) := by
    intro k
    simp [curve,knot,rd]
  obtain ⟨base,cube⟩ := measured ⟨len,fun k => by rw [rd,rd]; omega⟩ f
  have e : scaled policy (fun _ => c) = fun p j _ => price [(c,1)] p j := by
    funext p j u
    simp [scaled,price,scaleAt,curve,Grid.hinge,Nat.mul_assoc]
  rw [←e,scanned] at base
  rw [scanned] at cube
  have h := thin_append (w := fun _ => c) (legal 23 1048553) (at_twenty m)
    (fun _ => Nat.le_refl _) [] 1
  simp only [List.length_nil,Nat.pow_zero,Nat.mul_one] at h
  unfold Priced
  apply Nat.le_trans h
  rw [den_append,←Nat.mul_assoc z]
  apply Nat.mul_le_mul_right
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < weight)
  rw [Nat.mul_add,Nat.mul_left_comm weight (tailRate * c^3)]
  apply Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_left weight base)
    (Nat.mul_le_mul_left _ cube))
  rw [Nat.mul_left_comm weight, Nat.mul_left_comm (tailRate*c^3),←Nat.mul_add]
  exact Nat.le_trans (Nat.mul_le_mul_left _ ok) (Nat.le_of_eq (by ac_rfl))

theorem twice (c : Nat) (X : Trials) (j d e : Nat) :
    thin policy (scaled policy (fun _ => c)) X (j+1) d =
    thin policy (scaled policy (fun _ => 2*c)) X j e := by
  induction X generalizing j d e with
  | nil => rfl
  | cons p X ih =>
    rw [thin,thin,ih (j+1) _ (e*p),ih (j+1) _ e,ih j _ e]
    simp only [scaled,Nat.pow_succ,Nat.mul_assoc]

theorem prepend {X : Trials} {c i j : Nat} (p z : Nat)
    (x : Priced X c i) (y : Priced X (2*c) j)
    (ok : weight*(2*c-policy p) + j + j + (2*p-policy p-2)*i ≤ z*(2*p-policy p)) :
    Priced (p::X) c z := by
  unfold Priced
  rw [thin,twice _ _ 0 _ 1,twice _ _ 0 _ 1,den]
  simp only [scaled,Nat.pow_zero,Nat.one_mul,Nat.mul_add,
    Nat.mul_left_comm weight (2*p-policy p-2)]
  apply Nat.le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.le_refl _) y) y)
    (Nat.mul_le_mul_left _ x))
  simpa only [Nat.add_mul,Nat.mul_assoc] using Nat.mul_le_mul_right (den policy X) ok

end NDCSGeneral.Q3.Next
