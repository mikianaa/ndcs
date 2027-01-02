import Std
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Q2Counterexample
abbrev Cube := List (Option Nat)
def fits : List Nat → Cube → Prop
  | [], _ => True
  | _ :: _, [] => True
  | x :: xs, a :: as => (a = none ∨ a = some x) ∧ fits xs as

def valid : List Nat → List Nat → Prop
  | [], [] => True
  | p :: ps, x :: xs => x < p ∧ valid ps xs
  | _, _ => False

def restrict (x : Nat) (cs : List Cube) : List Cube :=
  cs.filterMap fun c => match c with
    | [] => some []
    | none :: as => some as
    | some y :: as => if y = x then some as else none

def free (c : Cube) : Bool := c.all Option.isNone

def check : List Nat → List Cube → Bool
  | [], cs => !cs.isEmpty
  | p :: ps, cs =>
    if cs.any free then true
    else ((List.range p).map (fun x => restrict x cs)).eraseDups.all (check ps)

theorem free_fits (xs : List Nat) (c : Cube) (h : free c = true) : fits xs c := by
  induction xs generalizing c with
  | nil => trivial
  | cons x xs ih =>
    cases c with
    | nil => trivial
    | cons a as =>
      cases a with
      | none =>
        exact ⟨Or.inl rfl, ih as (by simpa [free] using h)⟩
      | some y => simp [free] at h

theorem restrict_sound (x : Nat) (cs : List Cube) (d : Cube)
    (h : d ∈ restrict x cs) (xs : List Nat) (hm : fits xs d) :
    ∃ c ∈ cs, fits (x :: xs) c := by
  simp only [restrict, List.mem_filterMap] at h
  obtain ⟨c, hc, he⟩ := h
  refine ⟨c, hc, ?_⟩
  cases c with
  | nil => trivial
  | cons a as =>
    cases a with
    | none =>
      simp at he
      subst d
      exact ⟨Or.inl rfl, hm⟩
    | some y =>
      change (if y = x then some as else none) = some d at he
      split at he
      next hxy =>
        simp at he
        subst d
        exact ⟨Or.inr (congrArg some hxy), hm⟩
      next => simp at he

theorem check_sound (ps : List Nat) (cs : List Cube)
    (h : check ps cs = true) (xs : List Nat) (hv : valid ps xs) :
    ∃ c ∈ cs, fits xs c := by
  induction ps generalizing cs xs with
  | nil =>
    cases xs with
    | nil =>
      cases cs with
      | nil => simp [check] at h
      | cons c cs => exact ⟨c, by simp, by trivial⟩
    | cons x xs => contradiction
  | cons p ps ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      have hx : x < p := hv.1
      have hv' : valid ps xs := hv.2
      simp only [check] at h
      split at h
      next hf =>
        rw [List.any_eq_true] at hf
        obtain ⟨c, hc, hf⟩ := hf
        exact ⟨c, hc, free_fits _ _ hf⟩
      next hf =>
        rw [List.all_eq_true] at h
        have hm : restrict x cs ∈ ((List.range p).map (fun x => restrict x cs)).eraseDups := by
          rw [List.mem_eraseDups]
          exact List.mem_map.mpr ⟨x, List.mem_range.mpr hx, rfl⟩
        obtain ⟨d, hd, hmatch⟩ := ih (restrict x cs) (h _ hm) xs hv'
        exact restrict_sound x cs d hd xs hmatch

def row (ps : List Nat) (a m : Nat) : Cube :=
  ps.map fun p => if p ∣ m then some (a % p) else none

def factorsLCM (ps : List Nat) (m : Nat) : Nat :=
  match ps with
    | [] => 1
    | p :: ps => if p ∣ m then Nat.lcm p (factorsLCM ps m) else factorsLCM ps m

theorem valid_residues (ps : List Nat) (hp : ∀ p ∈ ps, 0 < p) (n : Nat) :
    valid ps (ps.map fun p => n % p) := by
  induction ps with
  | nil => trivial
  | cons p ps ih =>
    exact ⟨Nat.mod_lt _ (hp p (by simp)), ih (fun q hq => hp q (by simp [hq]))⟩

theorem dvd_sub_of_mod_eq (p n a : Nat) (h : n % p = a % p) : p ∣ n - a := by
  have h1 : p ∣ n - n % p := Nat.dvd_sub_mod n
  have h2 : p ∣ a - a % p := Nat.dvd_sub_mod a
  have hh : n - a = (n - n % p) - (a - a % p) := by
    have hn := Nat.mod_le n p
    have ha := Nat.mod_le a p
    omega
  rw [hh]
  exact Nat.dvd_sub h1 h2

theorem row_dvd (ps : List Nat) (n a m : Nat)
    (h : fits (ps.map fun p => n % p) (row ps a m)) :
    factorsLCM ps m ∣ n - a ∧ factorsLCM ps m ∣ a - n := by
  induction ps with
  | nil => simp [factorsLCM]
  | cons p ps ih =>
    by_cases hp : p ∣ m
    · have hm : (some (a % p) = none ∨ some (a % p) = some (n % p)) ∧
          fits (ps.map fun p => n % p) (row ps a m) := by
        simpa [row, hp, fits] using h
      have he : n % p = a % p := by
        rcases hm.1 with h | h
        · contradiction
        · exact (Option.some.inj h).symm
      have ht := ih hm.2
      simpa [factorsLCM, hp] using
        And.intro (Nat.lcm_dvd (dvd_sub_of_mod_eq p n a he) ht.1)
          (Nat.lcm_dvd (dvd_sub_of_mod_eq p a n he.symm) ht.2)
    · have hm : fits (ps.map fun p => n % p) (row ps a m) := by
        simpa [row, hp, fits] using h
      simpa [factorsLCM, hp] using ih hm

theorem mod_eq_of_dvd_diffs (m n a : Nat) (h1 : m ∣ n - a) (h2 : m ∣ a - n) :
    n % m = a % m := by
  by_cases h : a ≤ n
  · have he : n = a + (n - a) := by omega
    calc
      n % m = (a + (n - a)) % m := congrArg (fun x => x % m) he
      _ = a % m := by rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd h1]; simp
  · have he : a = n + (a - n) := by omega
    symm
    calc
      a % m = (n + (a - n)) % m := congrArg (fun x => x % m) he
      _ = n % m := by rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd h2]; simp

def primes : List Nat := [2,3,5,7,11,13,17,19,23,29,31]
def classes : List (Nat × Nat) := [
  (0, 2),
  (0, 3),
  (1, 6),
  (2, 5),
  (8, 15),
  (29, 30),
  (4, 7),
  (5, 21),
  (41, 42),
  (8, 11),
  (20, 33),
  (65, 66),
  (10, 13),
  (11, 39),
  (77, 78),
  (14, 17),
  (32, 51),
  (101, 102),
  (16, 19),
  (17, 57),
  (113, 114),
  (20, 23),
  (44, 69),
  (137, 138),
  (26, 29),
  (56, 87),
  (173, 174),
  (28, 31),
  (29, 93),
  (185, 186),
  (0, 35),
  (50, 105),
  (65, 210),
  (11, 55),
  (56, 165),
  (101, 330),
  (3, 77),
  (59, 231),
  (269, 462),
  (220, 385),
  (815, 1155),
  (1025, 2310),
  (26, 65),
  (131, 195),
  (41, 390),
  (42, 91),
  (56, 273),
  (161, 546),
  (266, 455),
  (371, 1365),
  (1841, 2730),
  (94, 143),
  (17, 429),
  (83, 858),
  (61, 715),
  (1931, 2145),
  (281, 4290),
  (399, 1001),
  (2765, 3003),
  (1127, 6006),
  (2856, 5005),
  (12161, 15015),
  (7871, 30030),
  (51, 85),
  (86, 255),
  (461, 510),
  (71, 119),
  (344, 357),
  (617, 714),
  (176, 595),
  (806, 1785),
  (3221, 3570),
  (146, 935),
  (401, 2805),
  (3461, 5610),
  (1114, 1309),
  (554, 3927),
  (5111, 7854),
  (2731, 6545),
  (3326, 19635),
  (30101, 39270),
  (26, 187),
  (434, 561),
  (689, 1122),
  (76, 95),
  (191, 285),
  (401, 570),
  (79, 133),
  (23, 399),
  (233, 798),
  (576, 665),
  (1451, 1995),
  (1661, 3990),
  (751, 1045),
  (1226, 3135),
  (3791, 6270),
  (674, 1463),
  (884, 4389),
  (8675, 8778),
  (2291, 7315),
  (8276, 21945),
  (14261, 43890),
  (180, 209),
  (104, 627),
  (161, 1254),
  (29, 221),
  (302, 663),
  (641, 1326),
  (251, 1105),
  (1916, 3315),
  (4841, 6630),
  (981, 1547),
  (2801, 4641),
  (6455, 9282),
  (5181, 7735),
  (386, 23205),
  (9941, 46410),
  (1763, 2431),
  (4415, 7293),
  (7013, 14586),
  (9771, 12155),
  (31871, 36465),
  (63641, 72930),
  (11929, 17017),
  (19664, 51051),
  (76511, 102102),
  (53971, 85085),
  (61706, 255255),
  (107, 247),
  (146, 741),
  (563, 1482),
  (1096, 1235),
  (2501, 3705),
  (3281, 7410),
  (240, 1729),
  (1514, 5187),
  (4895, 10374),
  (2711, 8645),
  (16466, 25935),
  (50591, 51870),
  (3831, 13585),
  (5846, 40755),
  (2141, 81510),
  (6834, 19019),
  (36227, 57057),
  (55799, 114114),
  (52341, 95095),
  (138791, 285285),
  (35051, 570570),
  (620, 2717),
  (2843, 8151),
  (7289, 16302),
  (71, 323),
  (242, 969),
  (413, 1938),
  (261, 1615),
  (4631, 4845),
  (5771, 9690),
  (793, 2261),
  (4517, 6783),
  (3719, 13566),
  (3131, 11305),
  (9116, 33915),
  (15101, 67830),
  (91, 3553),
  (4613, 10659),
  (16241, 21318),
  (15766, 17765),
  (41606, 53295),
  (85211, 106590),
  (6911, 24871),
  (12896, 74613),
  (82133, 149226),
  (118176, 124355),
  (248516, 373065),
  (705371, 746130),
  (433, 4199),
  (10313, 12597),
  (10769, 25194),
  (12251, 20995),
  (37901, 62985),
  (89771, 125970),
  (10446, 29393),
  (3530, 88179),
  (66971, 176358),
  (118841, 146965),
  (270461, 440895),
  (322331, 881790),
  (414, 437),
  (737, 1311),
  (623, 2622),
  (946, 2185),
  (1706, 6555),
  (281, 13110),
  (604, 3059),
  (7919, 9177),
  (18293, 18354),
  (1136, 15295),
  (39041, 45885),
  (31061, 91770),
  (23081, 24035),
  (41321, 72105),
  (28211, 144210),
  (30396, 33649),
  (33455, 100947),
  (117245, 201894),
  (37711, 168245),
  (7121, 504735),
  (649511, 1009470),
  (2105, 4807),
  (9971, 14421),
  (25703, 28842),
  (1763, 7429),
  (9515, 22287),
  (17267, 44574),
  (10161, 37145),
  (32771, 111435),
  (169571, 222870),
  (6456, 52003),
  (29066, 156009),
  (103679, 312018),
  (74286, 260015),
  (0, 115),
  (185, 345),
  (485, 690),
  (3, 161),
  (395, 483),
  (143, 966),
  (535, 805),
  (605, 2415),
  (2285, 4830),
  (193, 253),
  (677, 759),
  (1481, 1518),
  (655, 1265),
  (380, 3795),
  (7025, 7590),
  (864, 1771),
  (3461, 5313),
  (9005, 10626),
  (1095, 8855),
  (25175, 26565),
  (41345, 53130),
  (0, 145),
  (320, 435),
  (785, 870),
  (3, 203),
  (584, 609),
  (353, 1218),
  (325, 1015),
  (500, 3045),
  (2705, 6090),
  (270, 319),
  (677, 957),
  (821, 1914),
  (765, 1595),
  (215, 4785),
  (5375, 9570),
  (941, 2233),
  (3230, 6699),
  (2999, 13398),
  (710, 11165),
  (22865, 33495),
  (15935, 66990),
  (130, 299),
  (338, 897),
  (521, 1794),
  (430, 1495),
  (3005, 4485),
  (2615, 8970),
  (682, 2093),
  (2684, 6279),
  (8249, 12558),
  (6065, 10465),
  (11630, 31395),
  (15725, 62790),
  (1602, 3289),
  (6893, 9867),
  (13217, 19734),
  (4385, 16445),
  (12965, 49335),
  (61265, 98670),
  (20324, 23023),
  (68372, 69069),
  (84080, 115115),
  (339335, 345345),
  (247, 377),
  (1118, 1131),
  (131, 2262),
  (625, 1885),
  (3785, 5655),
  (7295, 11310),
  (682, 2639),
  (2684, 7917),
  (1697, 15834),
  (1060, 13195),
  (21185, 39585),
  (2075, 79170),
  (1030, 4147),
  (3032, 12441),
  (15791, 24882),
  (5815, 20735),
  (45140, 62205),
  (1205, 124410),
  (2306, 29029),
  (62366, 87087),
  (9005, 145145),
  (69065, 435435),
  (17, 391),
  (86, 1173),
  (155, 2346),
  (615, 1955),
  (4985, 5865),
  (1535, 11730),
  (822, 2737),
  (500, 8211),
  (2915, 16422),
  (5330, 13685),
  (7745, 41055),
  (51215, 82110),
  (2800, 4301),
  (9125, 21505),
  (20786, 30107),
  (1305, 150535),
  (133, 667),
  (1352, 2001),
  (3905, 4002),
  (455, 3335),
  (7010, 10005),
  (13565, 20010),
  (4112, 4669),
  (2663, 14007),
  (15221, 28014),
  (2250, 23345),
  (52160, 70035),
  (78725, 140070),
  (1238, 7337),
  (5792, 22011),
  (43259, 44022),
  (25020, 36685),
  (14900, 110055),
  (91835, 220110),
  (34128, 51359),
  (74378, 154077),
  (100943, 308154),
  (214770, 256795),
  (281585, 770385),
  (1078535, 1540770),
  (31, 155),
  (311, 465),
  (281, 930),
  (3, 217),
  (500, 651),
  (563, 1302),
  (626, 1085),
  (1991, 3255),
  (101, 6510),
  (40, 341),
  (227, 1023),
  (755, 2046),
  (601, 1705),
  (1811, 5115),
  (6431, 10230),
  (1844, 2387),
  (6464, 7161),
  (3923, 14322),
  (6156, 11935),
  (34646, 35805),
  (3461, 71610),
  (393, 403),
  (146, 1209),
  (1511, 2418),
  (641, 2015),
  (2006, 6045),
  (3371, 12090),
  (486, 2821),
  (7493, 8463),
  (395, 16926),
  (12421, 14105),
  (41996, 42315),
  (43361, 84630),
  (579, 4433),
  (7586, 13299),
  (23459, 26598),
  (8081, 22165),
  (63851, 66495),
  (119621, 132990),
  (20016, 31031),
  (27023, 93093),
  (2999, 186186),
  (241, 527),
  (428, 1581),
  (1109, 3162),
  (1296, 2635),
  (5666, 7905),
  (7961, 15810),
  (2845, 3689),
  (10937, 11067),
  (3713, 22134),
  (8116, 18445),
  (41471, 55335),
  (20051, 110670),
  (4550, 5797),
  (16331, 17391),
  (28079, 34782),
  (28266, 28985),
  (16826, 86955),
  (98171, 173910),
  (212, 589),
  (554, 1767),
  (1049, 3534),
  (1391, 2945),
  (1886, 8835),
  (461, 17670),
  (367, 4123),
  (1298, 12369),
  (19463, 24738),
  (16271, 20615),
  (34436, 61845),
  (68351, 123690),
  (2196, 6479),
  (14318, 19437),
  (14813, 38874),
  (20456, 32395),
  (20951, 97185),
  (46031, 194370),
  (33568, 45353),
  (71606, 136059),
  (188723, 272118),
  (226761, 226765)
]
def rows : List Cube := classes.map (fun c => row primes c.1 c.2)

theorem check_certificate : check primes rows = true := by native_decide
theorem factor_certificate :
    classes.all (fun c => decide (factorsLCM primes c.2 = c.2)) = true := by decide +kernel
theorem positive_primes : ∀ p ∈ primes, 0 < p := by
  intro p hp
  have h : primes.all (fun q => decide (0 < q)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h p hp)
theorem coversNat (n : Nat) : ∃ c ∈ classes, n % c.2 = c.1 := by
  obtain ⟨r, hr, hm⟩ := check_sound primes rows check_certificate
    (primes.map fun p => n % p) (valid_residues primes positive_primes n)
  obtain ⟨c, hc, he⟩ := List.mem_map.mp hr
  rw [← he] at hm
  have ht := row_dvd primes n c.1 c.2 hm
  have hfactor := List.all_eq_true.mp factor_certificate c hc
  have hfactor' : factorsLCM primes c.2 = c.2 := of_decide_eq_true hfactor
  rw [hfactor'] at ht
  have heq := mod_eq_of_dvd_diffs c.2 n c.1 ht.1 ht.2
  have hlt : classes.all (fun c => decide (c.1 < c.2)) = true := by decide +kernel
  have hc' : c.1 < c.2 := of_decide_eq_true (List.all_eq_true.mp hlt c hc)
  exact ⟨c, hc, heq.trans (Nat.mod_eq_of_lt hc')⟩
#print axioms coversNat

def period : Nat := 200560490130

def goodParity (c : Nat × Nat) : Bool :=
  if 2 ∣ c.2 then decide ((c.2 = 2 ∧ c.1 % 2 = 0) ∨
      (6 ∣ c.2 ∧ c.1 % 2 = 1)) else true
theorem parity_certificate : classes.all goodParity = true := by decide +kernel
theorem moduli_distinct : (classes.map Prod.snd).Nodup := by decide +kernel
theorem length_certificate : classes.length = 430 := by decide +kernel
theorem class_certificate :
    classes.all (fun c => decide (1 < c.2 ∧ c.1 < c.2 ∧ c.2 ∣ period)) = true := by decide +kernel
theorem class_props (c : Nat × Nat) (hc : c ∈ classes) :
    1 < c.2 ∧ c.1 < c.2 ∧ c.2 ∣ period :=
  of_decide_eq_true (List.all_eq_true.mp class_certificate c hc)
theorem parity_props (c : Nat × Nat) (hc : c ∈ classes) (he : 2 ∣ c.2) :
    (c.2 = 2 ∧ c.1 % 2 = 0) ∨ (6 ∣ c.2 ∧ c.1 % 2 = 1) := by
  have h := List.all_eq_true.mp parity_certificate c hc
  simpa [goodParity, he] using h

theorem gcd_two_disjoint (c d : Nat × Nat) (hc : c ∈ classes) (hd : d ∈ classes)
    (hn : c.2 ≠ d.2) (hg : Nat.gcd c.2 d.2 = 2) :
    c.1 % 2 ≠ d.1 % 2 := by
  have hc2 : 2 ∣ c.2 := hg ▸ Nat.gcd_dvd_left c.2 d.2
  have hd2 : 2 ∣ d.2 := hg ▸ Nat.gcd_dvd_right c.2 d.2
  rcases parity_props c hc hc2 with hco | hce <;>
    rcases parity_props d hd hd2 with hdo | hde
  · exact False.elim (hn (hco.1.trans hdo.1.symm))
  · rw [hco.2, hde.2]; decide
  · rw [hce.2, hdo.2]; decide
  · have h6 := Nat.dvd_gcd hce.1 hde.1
    rw [hg] at h6
    exact False.elim ((by decide : ¬ 6 ∣ 2) h6)

def SqFree (m : Nat) : Prop := ∀ k : Nat, 1 < k → ¬ k*k ∣ m

theorem sf_of_dvd (a b : Nat) (h : a ∣ b) (hs : SqFree b) : SqFree a := by
  intro k hk kd
  exact hs k hk (Nat.dvd_trans kd h)

theorem sf_mul (a b : Nat) (ha : SqFree a) (hb : SqFree b) (hc : Nat.Coprime a b) :
    SqFree (a*b) := by
  intro k hk h
  have hd : k ∣ a*b := Nat.dvd_trans (Nat.dvd_mul_right k k) h
  obtain ⟨u,v,hu,hv,he⟩ := Nat.dvd_mul.mp hd
  have huc : Nat.Coprime u b := hc.coprime_dvd_left hu
  have hvc : Nat.Coprime v a := hc.symm.coprime_dvd_left hv
  have huu : u*u ∣ a*b := Nat.dvd_trans
    (Nat.mul_dvd_mul (show u ∣ k from he ▸ Nat.dvd_mul_right u v)
      (show u ∣ k from he ▸ Nat.dvd_mul_right u v)) h
  have hvv : v*v ∣ a*b := Nat.dvd_trans
    (Nat.mul_dvd_mul (show v ∣ k from he ▸ Nat.dvd_mul_left v u)
      (show v ∣ k from he ▸ Nat.dvd_mul_left v u)) h
  have hua : u*u ∣ a := (Nat.coprime_mul_iff_left.mpr ⟨huc,huc⟩).dvd_of_dvd_mul_right huu
  have hvb : v*v ∣ b := (Nat.coprime_mul_iff_left.mpr ⟨hvc,hvc⟩).dvd_of_dvd_mul_left hvv
  have hu1 : u ≤ 1 := by
    by_cases h' : u ≤ 1
    · exact h'
    · exact False.elim (ha u (by omega) hua)
  have hv1 : v ≤ 1 := by
    by_cases h' : v ≤ 1
    · exact h'
    · exact False.elim (hb v (by omega) hvb)
  have hmul : u*v ≤ 1*1 := Nat.mul_le_mul hu1 hv1
  omega

theorem small_sf (m : Nat) (hm : 0 < m ∧ m ≤ 31)
    (h : (List.range 32).all (fun k => decide (1 < k → ¬ k*k ∣ m)) = true) :
    SqFree m := by
  intro k hk hd
  have hlt : k < 32 := by
    have hle := Nat.le_of_dvd hm.1 hd
    by_cases h' : k < 32
    · exact h'
    · have hm' := Nat.mul_le_mul (show 32 ≤ k by omega) (show 32 ≤ k by omega)
      omega
  exact (of_decide_eq_true (List.all_eq_true.mp h k (List.mem_range.mpr hlt))) hk hd
theorem sf_primes : ∀ p ∈ primes, SqFree p := by
  intro p hp
  have h : primes.all (fun p => decide (0 < p ∧ p ≤ 31) &&
      (List.range 32).all (fun k => decide (1 < k → ¬ k*k ∣ p))) = true := by decide +kernel
  have h' := List.all_eq_true.mp h p hp
  rw [Bool.and_eq_true] at h'
  exact small_sf p (of_decide_eq_true h'.1) h'.2
def prodN : List Nat → Nat
  | [] => 1
  | p :: ps => p * prodN ps

theorem coprime_prod (p : Nat) (ps : List Nat) (h : ∀ q ∈ ps, Nat.Coprime p q) :
    Nat.Coprime p (prodN ps) := by
  induction ps with
  | nil => simp [prodN]
  | cons q qs ih =>
    rw [prodN, Nat.coprime_mul_iff_right]
    exact ⟨h q (by simp), ih (fun r hr => h r (by simp [hr]))⟩

theorem sf_product (ps : List Nat) (hs : ∀ p ∈ ps, SqFree p)
    (hc : ps.Pairwise Nat.Coprime) : SqFree (prodN ps) := by
  induction ps with
  | nil =>
    intro k hk hd
    have hle := Nat.le_of_dvd (by decide : 0 < 1) hd
    have hh := Nat.mul_le_mul (show 2 ≤ k by omega) (show 2 ≤ k by omega)
    omega
  | cons p ps ih =>
    rw [prodN]
    have hcp := List.pairwise_cons.mp hc
    exact sf_mul p (prodN ps) (hs p (by simp))
      (ih (fun q hq => hs q (by simp [hq])) hcp.2) (coprime_prod p ps hcp.1)

theorem sf_period : SqFree period := by
  have h := sf_product primes sf_primes (by decide)
  exact h
theorem squarefree_moduli (c : Nat × Nat) (hc : c ∈ classes) : SqFree c.2 :=
  sf_of_dvd c.2 period (class_props c hc).2.2 sf_period
#print axioms squarefree_moduli
#print axioms gcd_two_disjoint

theorem coversInt (z : Int) : ∃ c ∈ classes, z % (c.2 : Int) = (c.1 : Int) := by
  have hp : 0 ≤ z % (period : Int) := Int.emod_nonneg _ (by decide)
  let n := (z % (period : Int)).toNat
  have hn : (n : Int) = z % (period : Int) := Int.toNat_of_nonneg hp
  obtain ⟨c,hc,hmod⟩ := coversNat n
  have hd : (c.2 : Int) ∣ (period : Int) :=
    Int.natCast_dvd_natCast.mpr (class_props c hc).2.2
  refine ⟨c,hc,?_⟩
  calc
    z % (c.2 : Int) = (z % (period : Int)) % (c.2 : Int) := (Int.emod_emod_of_dvd z hd).symm
    _ = (n : Int) % (c.2 : Int) := by rw [hn]
    _ = (c.1 : Int) := by rw [← Int.natCast_emod, hmod]

theorem disjointInt (c d : Nat × Nat) (hc : c ∈ classes) (hd : d ∈ classes)
    (hn : c.2 ≠ d.2) (hg : Nat.gcd c.2 d.2 = 2) :
    ¬ ∃ z : Int, z % (c.2 : Int) = (c.1 : Int) ∧ z % (d.2 : Int) = (d.1 : Int) := by
  intro ⟨z,hc',hd'⟩
  have hc2 : 2 ∣ c.2 := hg ▸ Nat.gcd_dvd_left c.2 d.2
  have hd2 : 2 ∣ d.2 := hg ▸ Nat.gcd_dvd_right c.2 d.2
  have h1 : (2 : Int) ∣ (c.2 : Int) := Int.natCast_dvd_natCast.mpr hc2
  have h2 : (2 : Int) ∣ (d.2 : Int) := Int.natCast_dvd_natCast.mpr hd2
  have e1 : (c.1 : Int) % 2 = z % 2 := by rw [← hc', Int.emod_emod_of_dvd z h1]
  have e2 : (d.1 : Int) % 2 = z % 2 := by rw [← hd', Int.emod_emod_of_dvd z h2]
  have e3 : ((c.1 % 2 : Nat) : Int) = ((d.1 % 2 : Nat) : Int) := by
    rw [Int.natCast_emod, Int.natCast_emod]
    change (c.1 : Int) % 2 = (d.1 : Int) % 2
    exact e1.trans e2.symm
  exact gcd_two_disjoint c d hc hd hn hg (Int.ofNat.inj e3)

theorem counterexample :
    ∃ D : List (Nat × Nat),
      D.length = 430 ∧ (D.map Prod.snd).Nodup ∧
      (∀ c ∈ D, 1 < c.2 ∧ SqFree c.2) ∧
      (∀ z : Int, ∃ c ∈ D, z % (c.2 : Int) = (c.1 : Int)) ∧
      (∀ c ∈ D, ∀ d ∈ D, c.2 ≠ d.2 → Nat.gcd c.2 d.2 = 2 →
        ¬ ∃ z : Int, z % (c.2 : Int) = (c.1 : Int) ∧ z % (d.2 : Int) = (d.1 : Int)) := by
  exact ⟨classes, length_certificate, moduli_distinct,
    fun c hc => ⟨(class_props c hc).1, squarefree_moduli c hc⟩,
    coversInt, fun c hc d hd => disjointInt c d hc hd⟩
#print axioms counterexample
end Q2Counterexample
