import NDCSGeneral.Q3.SingleRate

namespace NDCSGeneral.Q3.Ten
open DP Sieve Three Forward Nine
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

theorem unit1 (n : Nat) : Small front (Deep.route ++ strip 262144 n) 1 1 :=
  shift_price (long_price n _ _ (by decide) (by decide +kernel))

theorem unit2 (n : Nat) : Small front (Deep.route ++ strip 262144 n) 2 4 :=
  shift_price (long_price n _ _ (by decide) (by decide +kernel))

theorem unit3 (n : Nat) : Small front (Deep.route ++ strip 262144 n) 3 13 :=
  shift_price (long_price n _ _ (by decide) (by decide +kernel))

theorem unit4 (n : Nat) : Small front (Deep.route ++ strip 262144 n) 4 40 :=
  shift_price (long_price n _ _ (by decide) (by decide +kernel))

theorem unit5 (n : Nat) : Small front (Deep.route ++ strip 262144 n) 5 67 :=
  shift_price (long_price n _ _ (by decide) (by decide +kernel))

theorem unit6 (n : Nat) : Small front (Deep.route ++ strip 262144 n) 6 150 :=
  shift_price (long_price n _ _ (by decide) (by decide +kernel))

theorem unit8 (n : Nat) : Small front (Deep.route ++ strip 262144 n) 8 445 :=
  shift_price (long_price n _ _ (by decide) (by decide +kernel))

theorem unit10 (n : Nat) : Small front (Deep.route ++ strip 262144 n) 10 745 :=
  shift_price (long_price n _ _ (by decide) (by decide +kernel))

theorem unit11 (n : Nat) : Small front (Deep.route ++ strip 262144 n) 11 1177 :=
  shift_price (long_price n _ _ (by decide) (by decide +kernel))

theorem unit12 (n : Nat) : Small front (Deep.route ++ strip 262144 n) 12 1610 :=
  shift_price (long_price n _ _ (by decide) (by decide +kernel))

theorem unit16 (n : Nat) : Small front (Deep.route ++ strip 262144 n) 16 4069 :=
  shift_price (long_price n _ _ (by decide) (by decide +kernel))

theorem unit20 (n : Nat) : Small front (Deep.route ++ strip 262144 n) 20 6562 :=
  shift_price (long_price n _ _ (by decide) (by decide +kernel))

theorem unit22 (n : Nat) : Small front (Deep.route ++ strip 262144 n) 22 8461 :=
  shift_price (long_price n _ _ (by decide) (by decide +kernel))

theorem unit24 (n : Nat) : Small front (Deep.route ++ strip 262144 n) 24 10367 :=
  shift_price (long_price n _ _ (by decide) (by decide +kernel))

theorem unit32 (n : Nat) : Small front (Deep.route ++ strip 262144 n) 32 19447 :=
  shift_price (long_price n _ _ (by decide) (by decide +kernel))

theorem unit40 (n : Nat) : Small front (Deep.route ++ strip 262144 n) 40 28714 :=
  shift_price (long_price n _ _ (by decide) (by decide +kernel))

theorem unit44 (n : Nat) : Small front (Deep.route ++ strip 262144 n) 44 34876 :=
  shift_price (long_price n _ _ (by decide) (by decide +kernel))

theorem unit48 (n : Nat) : Small front (Deep.route ++ strip 262144 n) 48 41077 :=
  shift_price (long_price n _ _ (by decide) (by decide +kernel))

theorem unit64 (n : Nat) : Small front (Deep.route ++ strip 262144 n) 64 69138 :=
  shift_price (long_price n _ _ (by decide) (by decide +kernel))

theorem unit80 (n : Nat) : Small front (Deep.route ++ strip 262144 n) 80 98207 :=
  shift_price (long_price n _ _ (by decide) (by decide +kernel))

theorem unit88 (n : Nat) : Small front (Deep.route ++ strip 262144 n) 88 116228 :=
  shift_price (long_price n _ _ (by decide) (by decide +kernel))

theorem unit96 (n : Nat) : Small front (Deep.route ++ strip 262144 n) 96 134500 :=
  shift_price (long_price n _ _ (by decide) (by decide +kernel))

theorem unit128 (n : Nat) : Small front (Deep.route ++ strip 262144 n) 128 215883 :=
  shift_price (long_price n _ _ (by decide) (by decide +kernel))

theorem unit160 (n : Nat) : Small front (Deep.route ++ strip 262144 n) 160 303060 :=
  shift_price (long_price n _ _ (by decide) (by decide +kernel))

theorem unit176 (n : Nat) : Small front (Deep.route ++ strip 262144 n) 176 355252 :=
  shift_price (long_price n _ _ (by decide) (by decide +kernel))

theorem unit256 (n : Nat) : Small front (Deep.route ++ strip 262144 n) 256 653704 :=
  shift_price (long_price n _ _ (by decide) (by decide +kernel))

theorem unit320 (n : Nat) : Small front (Deep.route ++ strip 262144 n) 320 935820 :=
  shift_price (long_price n _ _ (by decide) (by decide +kernel))

theorem unit352 (n : Nat) : Small front (Deep.route ++ strip 262144 n) 352 2898776 :=
  largeTariff n _ _ (by decide +kernel)

theorem unit640 (n : Nat) : Small front (Deep.route ++ strip 262144 n) 640 6187529 :=
  largeTariff n _ _ (by decide +kernel)

theorem unit704 (n : Nat) : Small front (Deep.route ++ strip 262144 n) 704 7109986 :=
  largeTariff n _ _ (by decide +kernel)


end NDCSGeneral.Q3.Ten
