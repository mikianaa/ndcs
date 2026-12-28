import NDCSGeneral.Q3.LedgerRows

namespace NDCSGeneral.Q3.Eleven
open DP Sieve Three Grid Twenty Pure Tail After Next
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

def entries : List Nat → List Nat → Curve
  | k::K, y::Y => (k,y)::entries K Y
  | _, _ => []

def magnify (a : Nat) (R : Curve) : Curve := R.map (fun x => (x.1,a*x.2))
def mass (S : Deep.Shares) := S.flatMap (fun x => magnify x.2 x.1)
def chargeSum (S : Deep.Shares) (Q : QuoteFn) :=
  tally S fun x => x.2 * Q (Deep.mixture x.1)
def atoms (R : Curve) : Deep.Shares := R.map fun x => ([(x.1,1)],x.2)
def heavy (G : Deep.Shares) : Deep.Shares := G.map fun x => (x.1,weight*x.2)
def laws (G : Deep.Shares) (R : Curve) := heavy G ++ atoms R
def cubic (n : Nat) := (List.range n).map fun i => (i,6*i)

def meter := magnify weight (entries (List.range 320) result.bins) ++
  magnify (tailRate * result.st.cube) ((0,1)::cubic 320)

theorem cat_curve (L R : Curve) (f : ShapeFn) :
    curve (L++R) f = curve L f + curve R f := by
  induction L with
  | nil => simp [curve]
  | cons x L ih => cases x; rw [List.cons_append,curve,curve,ih,Nat.add_assoc]

theorem scale_curve (a : Nat) (R : Curve) (f : ShapeFn) :
    curve (magnify a R) f = a * curve R f := by
  induction R with
  | nil => simp [magnify,curve]
  | cons x R ih =>
    cases x
    unfold magnify at *
    rw [List.map_cons,curve,curve,ih,Nat.mul_add,Nat.mul_assoc]

theorem entries_eq (X Y : List Nat) (f : ShapeFn) :
    curve (entries X Y) f = value Y (X.map f) := by
  induction X generalizing Y with
  | nil => cases Y <;> rfl
  | cons i X ih =>
    cases Y with
    | nil => rfl
    | cons y Y => rw [entries,curve,List.map_cons,value,ih]

theorem cubic_eq (n : Nat) (f : ShapeFn) : curve (cubic n) f = sum6 f n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold cubic at *
    rw [List.range_succ,List.map_append,cat_curve,ih,sum6]
    simp [curve]

theorem meter_eq (Q : QuoteFn) : curve meter (heights Q) = ceiling Q := by
  rw [meter,cat_curve,scale_curve,entries_eq,scale_curve,curve,cubic_eq,Nat.one_mul,
    Nat.mul_right_comm tailRate]
  rfl

theorem atom_eq (R : Curve) (Q : QuoteFn) :
    chargeSum (atoms R) Q = curve R (heights Q) := by
  induction R with
  | nil => rfl
  | cons x R ih =>
    have eq (k : Nat) : Deep.mixture [(k,1)] = knot k := by
      funext j; simp [Deep.mixture,curve]
    cases x
    unfold chargeSum atoms at *
    rw [List.map_cons,tally_cons,ih,curve]
    dsimp only
    rw [eq]; rfl

theorem refund (F : ShapeFn) (ok : ConvexDown F) (G : Deep.Shares) (Q : QuoteFn) :
    weight * curve (mass G) F ≤
      weight * Deep.rebate Q (chords F 320) G + chargeSum (heavy G) Q := by
  induction G with
  | nil => simp [mass,heavy,chargeSum,curve,tally,Deep.rebate]
  | cons x G ih =>
    obtain ⟨R,a⟩ := x
    have eq : curve (chords F 320) (Deep.mixture R) = curve R F := by
      rw [Deep.interchange]; simp only [interpolate_exact ok]
    unfold mass heavy Deep.rebate chargeSum at *
    rw [List.flatMap_cons,cat_curve,scale_curve,List.map_cons,tally_cons,tally_cons]
    dsimp only
    rw [eq,Nat.mul_add,Nat.mul_add weight (a*_),Nat.add_add_add_comm]
    apply Nat.add_le_add _ ih
    rw [←Nat.mul_assoc,←Nat.mul_assoc,←Nat.mul_add]
    exact Nat.mul_le_mul_left _ (by omega)

def balance (G : Deep.Shares) (R : Curve) := magnify weight (mass G) ++ R

theorem net {G : Deep.Shares} {R : Curve} (test : sameCurve meter (balance G R))
    (Q : QuoteFn) (ok : ConvexDown (heights Q)) :
    ceiling Q ≤ weight * Deep.rebate Q (chords (heights Q) 320) G + chargeSum (laws G R) Q := by
  have eq : chargeSum (laws G R) Q = chargeSum (heavy G) Q + chargeSum (atoms R) Q := by
    simp [chargeSum,laws,tally]
  rw [←meter_eq,unpack test,balance,cat_curve,scale_curve,eq,atom_eq,←Nat.add_assoc]
  exact Nat.add_le_add (refund _ ok G Q) (Nat.le_refl _)

end NDCSGeneral.Q3.Eleven
