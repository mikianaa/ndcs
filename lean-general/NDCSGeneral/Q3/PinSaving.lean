import NDCSGeneral.Q3.PinBound
namespace NDCSGeneral.Q3.Thirteen
open DP Sieve Three Cells Forward Twelve
set_option maxHeartbeats 4000000
variable {A B C D U : ListAt} {p a b c i j n e d w : Nat} {S L : Trials} {k : Scheme} {f : Nat → Nat}


theorem save_five : den schedule beginList ≤ 4*bill schedule (single 5 1) beginList [] := by
  rw [middle_eq]
  change den schedule (5::_) ≤ 4*bill schedule (single 5 1) (5::_) []
  rw [den,bill,show single 5 1 5 [] = 2 by decide,show 2*5-schedule 5=8 by decide]
  omega

theorem rebate {F : Nat → Test} (cost : Priced (fun i S => F i S + single 5 1 i S) (1165*10^33)) :
    Priced F (915*10^33) := by
  unfold Priced at *
  rw [bill_add,Nat.mul_add] at cost
  have := Nat.mul_le_mul_left weight save_five
  unfold weight at *
  omega

theorem three_bound (hp : Leaf p) (ha : Leaf a) (hb : Leaf b) (pa : p ≠ a)
    (pb : p ≠ b) (ab : a ≠ b) (m : Pinned U p) (n : Pinned U a) (r : Pinned U b) :
    Fits U Pin.threeQ.k.left (paint [p,a,b] []) := by
  intro i L hi ps t
  have x : For i L := ⟨hi,ps⟩
  obtain ⟨g,l⟩ := three (occurs x hp (m _ t)) (occurs x ha (n _ t)) (occurs x hb (r _ t))
    pa pb ab (paint [p,a,b] [])
  rw [List.length_cons] at l
  exact .inl ⟨by omega,Nat.le_trans (Nat.add_le_add
    (Nat.add_le_add (paint_lo (by simp) _) (paint_lo (by simp) _)) (paint_lo (by simp) _)) g⟩

theorem save_three (u : Fits A Pin.threeQ.k.left f) (v : Fits B Pin.threeQ.k.right f)
    (m : ¬C 5) (cost : Priced (Pin.price Pin.threeQ.k f) (1165*10^33)) :
    Priced (rowFee (lists A B C)) (915*10^33) := by
  apply rebate
  apply Nat.le_trans (Nat.mul_le_mul_left _ (pr_le _)) cost
  intro i hi S ps
  have x := specific u hi ps
  have y := specific v hi ps
  have z := cap_indicator C S i
  have loss : Pin.loss Pin.threeQ.k (f i) = 0 := by simp [Pin.loss,Pin.threeQ]
  simp only [rowFee,lists_cap,Pin.price,Pin.amount,List.length_map,Nat.zero_add,loss,single,Nat.mul_one]
  split
  · next e =>
    subst i
    have := lose_indicator m S
    rw [show schedule 5 = 2 by decide] at *
    omega
  omega

end NDCSGeneral.Q3.Thirteen
