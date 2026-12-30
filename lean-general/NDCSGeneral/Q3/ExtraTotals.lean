import NDCSGeneral.Q3.ExtraTail
import NDCSGeneral.Q3.GridReserve
import NDCSGeneral.Q3.ExtraJoin

namespace NDCSGeneral.Q3.Grid
open DP Sieve Three Cells
variable {u : Kind} {D : Trials} {w : Nat → Nat} {k c x y z : Nat}

noncomputable def span (m : Nat) := strip 7 (262137+m)

theorem all_price (hw : Supported u D w) (hk : 2 ≤ u.k ∧ u.k ≤ 3)
    {a : Register → Account} (h : Tracks u a) (l : billCap u a ≤ factor u*x)
    (power : Power u k c) (pos : 0 < k)
    (ok : up (rate 0*c^3*meter128.st.cube) weight ≤ k*y) (le : x+y ≤ z) (m : Nat) :
    weight*bill plan (increase u w) (span m) [] ≤ den plan (span m)*z := by
  have start' := extra_run extra_walk h hw hk l
  have e := far_price hw power m y pos ok
  have cut := bill_join (increase u w) route (strip 262144 m) []
  rw [mass,mass,List.append_nil] at cut
  rw [show span m = route++strip 262144 m from strip_add ..,cut,den_append,Nat.mul_add,
    Nat.mul_left_comm weight]
  apply Nat.le_trans _ (Nat.mul_le_mul_left _ le)
  rw [Nat.mul_add (den plan route*_)]
  exact Nat.add_le_add (Nat.le_trans (Nat.mul_le_mul_left _ start') (Nat.le_of_eq (by ac_rfl))) e

theorem yes_total (hw : Supported yes7 D w) (m : Nat) :
    weight*bill plan (increase yes7 w) (span m) [] ≤ den plan (span m)*rent :=
  all_price (x := 571*10^32) (y := 156*10^32) (a := Register.a) hw (by decide) (fun _ _ => rfl)
    (by decide +kernel) power_yes (by decide) (by decide +kernel) (by decide +kernel) m

theorem plain_total (hw : Supported no7 D w) (m : Nat) :
    weight*bill plan (increase no7 w) (span m) [] ≤ den plan (span m)*(68*10^32) :=
  all_price (x := 48*10^32) (y := 20*10^32) (a := Register.b) hw (by decide) (fun _ _ => rfl)
    (by decide +kernel) power_plain (by decide) (by decide +kernel) (by decide +kernel) m

theorem both_total (hw : Supported both7 D w) (m : Nat) :
    weight*bill plan (increase both7 w) (span m) [] ≤ den plan (span m)*(273*10^32) :=
  all_price (x := 117*10^32) (y := 156*10^32) (a := Register.c) hw (by decide) (fun _ _ => rfl)
    (by decide +kernel) power_twice (by decide) (by decide +kernel) (by decide +kernel) m

end NDCSGeneral.Q3.Grid
