import NDCSGeneral.Q3.PinSaving
import NDCSGeneral.Q3.JoinThree
import NDCSGeneral.Q3.JoinRigid
namespace NDCSGeneral.Q3.Thirteen
open DP Sieve Three Cells Forward Twelve
set_option maxHeartbeats 4000000
variable {A B C D U : ListAt} {p a b c i j n e d w : Nat} {S L : Trials} {k : Scheme} {f : Nat → Nat}


namespace Pin
set_option maxHeartbeats 16000000
set_option maxRecDepth 48000
theorem three_price (lp : 7 ≤ p) (la : 7 ≤ a) (lb : 7 ≤ b) :
    Priced (price threeQ.k (paint [p,a,b] [])) (1165*10^33) :=
  pin_price threeCheck (ranked7 (a := 1) (b := 1) (c := 1) rfl (by decide) (by decide))
    (by decide +kernel) rfl rfl rfl rfl (by simp only [List.length_cons,List.length_nil]; decide)
    (by simp [paint,show 5 ≠ a by omega,show 5 ≠ p by omega,show 5 ≠ b by omega]; split <;> decide)

theorem rigid_price (p a : Nat) : Priced (price rigidQ.k (paint [p,a] [])) (900*10^33) := by
  have r := ranked4 (q := rigidQ) (a := 1) (b := 1) (c := 0) (d := 0) rfl (by decide) (by decide)
  have u := paint_budget [p,a] []
  apply checked_price _ rigidCheck u (cut := false) (fun t => by contradiction) (by decide +kernel)
  refine ⟨paint_color _ _,r.1,?_,prefer (paint_color _ _) r u (by decide)
    (fun _ m => m) (fun _ m n => (n m).elim)⟩
  intro i _
  simp [paint,rigidQ]; split <;> decide
end Pin

theorem twin_cross (o : Solid D) (z : NoOne D) (s : Solid C) (v : NoOne C)
    (h : Linked D C) (m : Meet D) : Twin D C := by
  apply coupled o z s v h m
  intro np nt i e
  obtain ⟨t,p,a,hp,ha,_,rfl⟩ := e
  have fit : Fits D Pin.rigidQ.k.left (paint [p,a] []) := by
    intro i L hi ps g
    have l := positive z hi g
    have : L.length ≠ 1 := fun e => np _ (edge_one o ⟨hi,ps⟩ g e)
    have : L.length ≠ 2 := fun e => nt _ g (four_high o ⟨hi,ps⟩ g e)
    exact .inr (.inr ⟨by omega,hit_two ⟨hi,ps⟩ hp ha (linked_pair (flip_link h) hp ha t.1 _ g)⟩)
  have pay := direct (C := C) (k := Pin.rigidQ.k) fit fit
    (fun i hi x => (v i hi x).elim) (Pin.rigid_price p a)
  exact reduce_price (triple_price_of pay) (by decide +kernel)

theorem three_paid (hp : Leaf p) (ha : Leaf a) (hb : Leaf b)
    (lp : 7 ≤ p) (la : 7 ≤ a) (lb : 7 ≤ b) (pa : p ≠ a) (pb : p ≠ b) (ab : a ≠ b)
    (m : Pinned A p) (n : Pinned A a) (o : Pinned A b)
    (r : Pinned B p) (s : Pinned B a) (t : Pinned B b) (x : ¬C 5) :
    Priced (rowFee (lists A B C)) (915*10^33) :=
  save_three (three_bound hp ha hb pa pb ab m n o)
    (three_bound hp ha hb pa pb ab r s t) x (Pin.three_price lp la lb)

end NDCSGeneral.Q3.Thirteen
