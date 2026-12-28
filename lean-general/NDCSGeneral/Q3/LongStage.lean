import NDCSGeneral.Q3.LongBlend

namespace NDCSGeneral.Q3.Wide
open DP Sieve Three Cells

variable {P D S : List Nat} {p : Nat} {s : Family} {b z : Int} {high hit : Bool} {m : Meter}

theorem direct_quote (st : Bounds plan P weight lastBin m.st)
    (h : high = true → hit = false) (hd : 0 < 2*p-plan p) :
    weight*mass plan P (fun S => quotes high hit p S.length) ≤
      den plan P*(2*p-plan p)*unit p m.st (item high hit) := by
  have e := fee_bound (c := 1920) st (quotes high hit p) (fun j _ => quotes_bound ..) hd
  rw [same_fee _ _ _ _ h] at e; exact e

def main (high : Bool) (p : Nat) (m : Meter) := unit p m.st (item high false)
def extra (hit : Bool) := if hit then 13*weight else 0

theorem price_bound (st : Bounds plan P weight lastBin m.st)
    (hd : 20 ≤ 2*p-plan p) (v : valid plan P) (ok : (tick p m).peak ≤ 13*weight)
    (high hit : Bool) :
    weight*mass plan P (fun S => quotes high hit p S.length) ≤
      den plan P*(2*p-plan p)*(main high p m+extra hit) := by
  have l : 0 < 2*p-plan p := by omega
  cases hit with
  | false => exact direct_quote st (fun _ => rfl) l
  | true =>
    cases high with
    | false =>
      apply Nat.le_trans (direct_quote st (by decide) l)
      apply Nat.mul_le_mul_left
      change unit p m.st special ≤ unit p m.st ordinary+13*weight
      simp only [tick,Nat.max_le] at ok
      omega
    | true =>
      have h : mass plan P (fun S => quotes true true p S.length) ≤
          mass plan P (fun S => quotes true false p S.length + 192) := mono (fun S _ => bonus_cap ..)
      rw [plus,normal v] at h
      apply Nat.le_trans (Nat.mul_le_mul_left weight h)
      rw [Nat.mul_add,Nat.mul_add (den plan P*_)]
      refine Nat.add_le_add (direct_quote st (fun _ => rfl) l) ?_
      change _ ≤ _*(13*weight)
      rw [Nat.mul_comm weight,←Nat.mul_assoc _ 13 weight,Nat.mul_assoc (den plan P) _ 13]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))

theorem stage (r : Restricted s b z high D) (nd : (P++first).Nodup)
    (pr : ∀ i ∈ P++first, Leaf i) (ord : Best first (P++first))
    (hp : Usable p) (gt : 11 < p) (st : Bounds plan P weight lastBin m.st)
    (v : valid plan P) (ok : (tick p m).peak ≤ 13*weight) :
    weight*mass plan (P++first) (billRow s b z p) ≤
      den plan P*(2*p-plan p)*(4*(main high p m+extra (decide (p ∈ D)))) := by
  let t := decide (p ∈ D)
  have sub : D.length ≤ first.length := by rw [r.size]; cases high <;> decide
  have e : mass plan (P++first) (billRow s b z p) ≤
      mass plan (P++first) (charge high t D p) := by
    apply mono
    intro S hs
    exact rule_bound r (hs.nodup nd) (fun i u => pr _ (hs.subset u)) hp
  have h := Nat.le_trans e (place nd (List.nodup_append.mp nd).2.1
    (List.subset_append_right ..) ord sub high t p)
  rw [blend nd] at h
  simp only [blended_eq,scale] at h
  apply Nat.le_trans (Nat.mul_le_mul_left weight h)
  rw [Nat.mul_left_comm weight,Nat.mul_left_comm (den plan P*_)]
  exact Nat.mul_le_mul_left 4 (price_bound st (high_denom hp.1 gt) v ok _ _)

end NDCSGeneral.Q3.Wide
