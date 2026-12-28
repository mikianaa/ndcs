import NDCSGeneral.Q3.EarlyCheck

namespace NDCSGeneral.Q3.Eleven
open DP Sieve Three Grid Twenty Pure Tail After Next
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
theorem bound1 (f : PairTest) {a0 a1 : Nat}
    (p0 : f [] [13] ≤ a0)
    (p1 : f [13] [] ≤ a1)
    : subsets [13] f ≤ (a1+a0) :=
  (Nat.add_le_add p1 p0)

theorem bound2 (f : PairTest) {a0 a1 a2 a3 : Nat}
    (p0 : f [] [17, 13] ≤ a0)
    (p1 : f [13] [17] ≤ a1)
    (p2 : f [17] [13] ≤ a2)
    (p3 : f [17, 13] [] ≤ a3)
    : subsets [17, 13] f ≤ ((a3+a2)+(a1+a0)) :=
  (Nat.add_le_add (Nat.add_le_add p3 p2) (Nat.add_le_add p1 p0))

theorem bound3 (f : PairTest) {a0 a1 a2 a3 a4 a5 a6 a7 : Nat}
    (p0 : f [] [19, 17, 13] ≤ a0)
    (p1 : f [13] [19, 17] ≤ a1)
    (p2 : f [17] [19, 13] ≤ a2)
    (p3 : f [17, 13] [19] ≤ a3)
    (p4 : f [19] [17, 13] ≤ a4)
    (p5 : f [19, 13] [17] ≤ a5)
    (p6 : f [19, 17] [13] ≤ a6)
    (p7 : f [19, 17, 13] [] ≤ a7)
    : subsets [19, 17, 13] f ≤ (((a7+a6)+(a5+a4))+((a3+a2)+(a1+a0))) :=
  (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add p7 p6) (Nat.add_le_add p5 p4)) (Nat.add_le_add (Nat.add_le_add p3 p2) (Nat.add_le_add p1 p0)))

theorem bound4 (f : PairTest) {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 : Nat}
    (p0 : f [] [23, 19, 17, 13] ≤ a0)
    (p1 : f [13] [23, 19, 17] ≤ a1)
    (p2 : f [17] [23, 19, 13] ≤ a2)
    (p3 : f [17, 13] [23, 19] ≤ a3)
    (p4 : f [19] [23, 17, 13] ≤ a4)
    (p5 : f [19, 13] [23, 17] ≤ a5)
    (p6 : f [19, 17] [23, 13] ≤ a6)
    (p7 : f [19, 17, 13] [23] ≤ a7)
    (p8 : f [23] [19, 17, 13] ≤ a8)
    (p9 : f [23, 13] [19, 17] ≤ a9)
    (p10 : f [23, 17] [19, 13] ≤ a10)
    (p11 : f [23, 17, 13] [19] ≤ a11)
    (p12 : f [23, 19] [17, 13] ≤ a12)
    (p13 : f [23, 19, 13] [17] ≤ a13)
    (p14 : f [23, 19, 17] [13] ≤ a14)
    (p15 : f [23, 19, 17, 13] [] ≤ a15)
    : subsets [23, 19, 17, 13] f ≤ ((((a15+a14)+(a13+a12))+((a11+a10)+(a9+a8)))+(((a7+a6)+(a5+a4))+((a3+a2)+(a1+a0)))) :=
  (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add p15 p14) (Nat.add_le_add p13 p12)) (Nat.add_le_add (Nat.add_le_add p11 p10) (Nat.add_le_add p9 p8))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add p7 p6) (Nat.add_le_add p5 p4)) (Nat.add_le_add (Nat.add_le_add p3 p2) (Nat.add_le_add p1 p0))))


end NDCSGeneral.Q3.Eleven
