import NDCSGeneral.Q3.Twinned
import NDCSGeneral.Q3.PinPrice
import NDCSGeneral.Q3.JoinMix
import NDCSGeneral.Q3.JoinDouble
namespace NDCSGeneral.Q3.Thirteen
open DP Sieve Three Cells Forward Twelve
set_option maxHeartbeats 4000000
variable {A B C D U : ListAt} {p a b c i j n e d w : Nat} {S L : Trials} {k : Scheme} {f : Nat → Nat}


namespace Pin
set_option maxHeartbeats 16000000
set_option maxRecDepth 48000

theorem pin_price {q : Quote} {v : Bill} {X Y : Trials}
    (c : Checked q v) (ranked : Ranked q [7,11,13]) (test : TestHead q v w true)
    (x : X.length = freq q.ref 1 head4) (y : Y.length = freq q.ref 4 head4)
    (a : X.length = freq q.ref 1 [7,11,13]) (b : Y.length = freq q.ref 4 [7,11,13])
    (cap : (0 < Y.length → 4 ≤ q.top) ∧ (0 < X.length → 1 ≤ q.top))
    (cut : paint X Y 5 = 0 ∧ paint X Y 7 ≠ 4) : Priced (price q.k (paint X Y)) w := by
  have u := paint_budget X Y
  have r := paint_budget X Y
  rw [x,y] at u
  rw [a,b] at r
  apply checked_price _ c u (fun _ => cut) test
  refine ⟨paint_color _ _,ranked.1,?_,prefer (paint_color _ _) ranked r (by decide)
    (by decide) ?_⟩
  · intro i _
    unfold paint
    split
    · next m => exact cap.1 (List.length_pos_of_mem m)
    split
    · next m => exact cap.2 (List.length_pos_of_mem m)
    exact Nat.zero_le _
  intro i m n
  simp [head4] at m
  simp at n
  have : i = 5 := by grind
  exact this.symm ▸ cut.1

theorem mix_price (lp : 7 ≤ p) (la : 11 ≤ a) :
    Priced (price mixQ.k (paint [p] [a])) (912*10^33) :=
  pin_price mixCheck (ranked7 (a := 4) (b := 1) (c := 0) rfl (by decide) (by decide))
    (by decide +kernel) rfl rfl rfl rfl (by simp only [List.length_cons,List.length_nil]; decide)
    (by simp [paint,show 5 ≠ a by omega,show 7 ≠ a by omega,show 5 ≠ p by omega]; split <;> decide)

theorem double_price (lp : 7 ≤ p) (la : 7 ≤ a) :
    Priced (price doubleQ.k (paint [p,a] [])) (900*10^33) :=
  pin_price doubleCheck (ranked7 (a := 1) (b := 1) (c := 0) rfl (by decide) (by decide))
    (by decide +kernel) rfl rfl rfl rfl (by simp only [List.length_cons,List.length_nil]; decide)
    (by simp [paint,show 5 ≠ a by omega,show 5 ≠ p by omega]; split <;> decide)

end Pin

end NDCSGeneral.Q3.Thirteen
