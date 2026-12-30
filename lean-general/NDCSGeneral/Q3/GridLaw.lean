import NDCSGeneral.Q3.GridDP

namespace NDCSGeneral.Q3.Grid
open DP Sieve Three
variable {V U : List Nat} {d : Nat}

def value : List Nat → List Nat → Nat
  | x::X, y::Y => x*y + value X Y
  | _, _ => 0

theorem bump_length (V : List Nat) (k a : Nat) : (bump V k a).length = V.length := by
  induction V generalizing k <;> cases k <;> simp [bump, *]

theorem bump_value (h : V.length = U.length) (k a : Nat) :
    value (bump V k a) U = value V U + a*read U k := by
  induction V generalizing U k with
  | nil =>
    have : U = [] := List.length_eq_zero_iff.mp h.symm
    subst U; simp [bump,value,DP.read]
  | cons v V ih =>
    cases U with
    | nil => simp at h
    | cons u U =>
      cases k with
      | zero => simp [value,bump,DP.read,Nat.add_mul]; omega
      | succ k =>
        rw [bump,value,value,ih (by simpa using h)]
        change _ = _ + a*read U k
        omega

def interpolate (U : List Nat) (t j : Nat) :=
  let e := 2*2^j
  let k := t/e
  (e-t%e)*read U k + t%e*read U (k+1)

theorem above (h : U.length = 10) {k : Nat} (l : 10 ≤ k) : read U k = 0 := by
  simp [DP.read,List.getElem?_eq_none (show U.length ≤ k by omega)]

theorem cons_dot (g : Nat → Nat) (L : List Nat) (y n j : Nat) :
    dot (fun i => g (j+i)) (y::L) (n+1) =
    g j*y + dot (fun i => g (j+1+i)) L n := by
  induction n with
  | zero => simp [dot,DP.read]
  | succ n ih =>
    rw [dot,ih,dot,show read (y::L) (n+1) = read L n by simp [DP.read],
      show j+(n+1)=j+1+n by omega,Nat.add_assoc]

theorem rounding (hd : 0 < d) (x y u : Nat) :
    x*u*y ≤ d*(up (x*y) d*u) := by
  rw [←Nat.mul_assoc,Nat.mul_right_comm x u]
  exact Nat.mul_le_mul_right _ (ceiling _ _ hd)

theorem fill_bound (t : Nat) (hd : 0 < d) (hu : U.length = 10) (L : List Nat) (j : Nat)
    (hv : V.length = 10) :
    (fill t d L j V).length = 10 ∧
    d*value V U + dot (fun i => interpolate U t (j+i)) L L.length ≤
    d*value (fill t d L j V) U := by
  induction L generalizing j V with
  | nil => simp [fill,dot,hv]
  | cons y L ih =>
    let e := 2*2^j
    let k := t/e
    let b := t%e
    rw [List.length_cons,cons_dot,fill]
    split
    · next l =>
      have z := ih (j+1) (V := bump (bump V k (up ((e-b)*y) d)) (k+1) (up (b*y) d))
        (by simp [bump_length,hv])
      refine ⟨z.1,Nat.le_trans ?_ z.2⟩
      rw [bump_value (by rw [bump_length,hv,hu]),bump_value (hv.trans hu.symm)]
      change _ + (((e-b)*read U k+b*read U (k+1))*y+_) ≤ _
      rw [Nat.add_mul,Nat.mul_add d,Nat.mul_add d]
      have := rounding hd (e-b) y (read U k)
      have := rounding hd b y (read U (k+1))
      omega
    next l =>
      have a : 10 ≤ k := Nat.le_of_not_gt l
      have z := ih (j+1) hv
      have eq : interpolate U t j = 0 := by
        change (e-b)*read U k+b*read U (k+1) = 0
        simp [above hu a,above hu (show 10 ≤ k+1 by omega)]
      simpa [eq] using z

def tariff (U : List Nat) (p j : Nat) := interpolate U (plan p) j

theorem tick_bound (hu : U.length = 10) (p : Nat) (m : Meter)
    (hd : 0 < 2*p-plan p) (hv : m.bins.length = 10) (hl : m.st.law.length = lastBin+1) :
    (tick p m).bins.length = 10 ∧ (tick p m).st.law.length = lastBin+1 ∧
    value m.bins U + fee lastBin (read U 0) (2*p-plan p) (tariff U p) m.st ≤
      value (tick p m).bins U := by
  let D := 2*p-plan p
  have z := fill_bound (plan p) hd hu m.st.law 0
    (V := bump m.bins 0 (up (2*m.st.bucket) D)) (by rw [bump_length,hv])
  refine ⟨z.1,by simp [tick,step,conv_len,hl],?_⟩
  have a := z.2
  rw [bump_value (hv.trans hu.symm),Nat.mul_add,hl] at a
  simp only [Nat.zero_add] at a
  have b := rounding hd 2 m.st.bucket (read U 0)
  change D*value m.bins U + D*(_*_) + dot (tariff U p) m.st.law (lastBin+1) ≤
    D*value (tick p m).bins U at a
  change _ + up _ D ≤ _
  have c : dot (tariff U p) m.st.law (lastBin+1) + 2*read U 0*m.st.bucket ≤
      D*(value (tick p m).bins U - value m.bins U) := by
    rw [Nat.mul_sub]; unfold D at *; omega
  rw [Nat.add_comm]
  apply Nat.add_le_of_le_sub
  · unfold D at *; exact Nat.le_of_mul_le_mul_left (by omega) hd
  unfold up
  apply (Nat.div_le_iff_le_mul_add_pred hd).mpr
  unfold D at *; omega

end NDCSGeneral.Q3.Grid
