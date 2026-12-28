import NDCSGeneral.Q3.TwentyBook

namespace NDCSGeneral.Q3.Twenty
open DP Sieve Three Grid

variable {r u w : Vec} {U : List Nat} {C : Curve} {Q : Book}

theorem excluded_book {n Z : Nat} (h : testBook r u w U C Q n Z)
    (z : ∀ x ∈ options false, ∀ y ∈ options false, Z ≤ target r u (mid x y) w) : ¬Possible r u := by
  rintro ⟨F,G,M,hf,hg,rfl,d⟩
  let L := strip 11 (262133+M)
  let f := offer20 r (allocate F G 11) (allocate F G 77) w F G
  have q := h
  simp only [testBook,Bool.and_eq_true] at q
  have law := (book_sound q.1.1).2.2
  have bound : 2*thin policy f L 0 1 ≤ thin policy (priceFor Q F) L 0 1 +
      thin policy (priceFor Q G) L 0 1 := by
    have x := thin_linear (τ := policy) f f 2 0 L 0 1
    have y := thin_linear (τ := policy) (priceFor Q F) (priceFor Q G) 1 1 L 0 1
    simp only [Nat.one_mul,Nat.zero_mul,Nat.add_zero] at x y
    rw [←x,←y]
    exact thin_mono (bound_book hf hg law) _ _ _
  have low : Z * den policy L ≤ thin policy f L 0 1 :=
    Nat.le_trans (Nat.mul_le_mul_right _ (z _ (hf 77) _ (hg 77))) (lower d w (by omega))
  have a : thin policy (priceFor Q F) L 0 1 < Z * den policy L := quoteBook h hf M
  have b : thin policy (priceFor Q G) L 0 1 < Z * den policy L := quoteBook h hg M
  omega

end NDCSGeneral.Q3.Twenty
