import NDCSGeneral.Q3.AfterTicket

namespace NDCSGeneral.Q3.After
open Grid Twenty Pure DP Sieve Three

theorem combine_ok (a b : Vec) (k : Nat) : LegalFees (combine a b (knot k)) := by
  simpa only [combine,knot,Nat.one_mul] using
    plus_ok (hinge_ok (fun e => e a) (fun _ => 1) (fun _ => k))
      (hinge_ok (fun e => e b) (fun _ => 2) (fun _ => k))

def paired (r u v a b : Vec) (F G : Choice) (p j n : Nat) :=
  total4 r u v (allocate F G n) (allocate F G (n*7)) (allocate F G (n*11))
    (allocate F G (n*77)) (combine a b (scaleAt p j))

theorem total_linear (r u v X Y Z T a b : Vec) (c d : Nat) (g h : Nat → Nat) :
    total4 r u v X Y Z T (combine a b (fun x => c*g x + d*h x)) =
    c*total4 r u v X Y Z T (combine a b g) + d*total4 r u v X Y Z T (combine a b h) := by
  unfold total4
  rw [←vs_mul,←vs_mul,←vs_add]
  congr 1; funext e
  simp only [Pure.bill,Pure.pool,combine,Nat.mul_add]
  ac_rfl

variable {F G : Choice} {r u v l a b w : Vec} {t : Ticket}

theorem pair_bound (hf : Allowed false F) (hg : Allowed false G) (low : below l v)
    (tab : Tables r u l a b t.U t.Q) (p j n : Nat) :
    2*paired r u v a b F G p j n ≤ priceFor t.Q F p j n + priceFor t.Q G p j n := by
  have pt (H : Choice) (hh : Allowed false H) (k : Nat) :
      total4 r u v (H n) (H (n*7)) (H (n*11)) (H (n*77)) (combine a b (knot k)) ≤
        read (t.Q (H n)) k :=
    Nat.le_trans (upper4 (combine_ok a b k) low (hh _) (hh _) (hh _)) (tab _ (hh n) k).1
  let f := fun g => total4 r u v (allocate F G n) (allocate F G (n*7))
    (allocate F G (n*11)) (allocate F G (n*77)) (combine a b g)
  have knt (k : Nat) : 2*f (knot k) ≤ read (t.Q (F n)) k + read (t.Q (G n)) k :=
    Nat.le_trans (middle4 (combine_ok a b k) ..) (Nat.add_le_add (pt F hf k) (pt G hg k))
  let e := 2*2^j
  have he : 0 < e := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
  let i := policy p/e
  let z := policy p%e
  have eq : scaleAt p j = fun x => (e-z)*knot i x + z*knot (i+1) x :=
    funext (interpolated e (policy p) he)
  have k := Nat.add_le_add (Nat.mul_le_mul_left (e-z) (knt i)) (Nat.mul_le_mul_left z (knt (i+1)))
  simp only [Nat.mul_add,Nat.mul_left_comm _ 2] at k
  rw [paired,eq,total_linear,Nat.mul_add]
  change _ ≤ (e-z)*read (t.Q (F n)) i + z*read (t.Q (F n)) (i+1) +
    ((e-z)*read (t.Q (G n)) i + z*read (t.Q (G n)) (i+1))
  unfold f at k; omega

theorem pair_price (hf : Allowed false F) (hg : Allowed false G) (low : below l v)
    (ck : check r u l a b t) (M : Nat) :
    thin policy (paired r u v a b F G) (strip 13 (262131+M)) 0 1 <
      t.Z * den policy (strip 13 (262131+M)) := by
  have z := thin_mono (τ := policy) (pair_bound (t := t) hf hg low (sound ck).2.2.1)
    (strip 13 (262131+M)) 0 1
  rw [thin_times,thin_plus] at z
  have x := After.quote ck hf M
  have y := After.quote ck hg M
  omega

def times13 (F : Choice) : Choice := fun n => F (n*13)

theorem local_eq (r m v x y z t a b c d w h : Nat) (g : Nat → Nat) :
    3*w*(5*Pure.bill r m v (fun n => g (2*n)) a b c d +
      (5*Pure.bill r m v (fun n => g (2*n)) x y z t + (120-h)*Pure.bill r m v g x y z t)) =
    3*Pure.bill r m v (fun n => w*(120-h)*g n + 5*w*g (2*n)) x y z t +
    3*Pure.bill r m v (fun n => 0*g n + 5*w*g (2*n)) a b c d := by
  simp only [Pure.bill,Pure.pool,Nat.mul_add,Nat.zero_mul,Nat.zero_add]
  ac_rfl

theorem later13 (r w b : Vec) (F G : Choice) (p j n : Nat) :
    later r (Twenty.triple w) F G (sched13 b) [13] p j n =
      paired r (allocate F G 11) (allocate F G 77) (ordinary w b) (doubleW w) F G p j n +
      paired r (allocate F G 11) (allocate F G 77) zeroW (doubleW w) (times13 F) (times13 G) p j n := by
  have dbl : scaleAt p (j+1) = fun x => scaleAt p j (2*x) := by
    funext x; simp only [scaleAt,Grid.hinge,Nat.pow_succ,Nat.mul_assoc]
  have eq (z : Nat) : 10*13-z-10 = 120-z := by omega
  have mul (y) : n*y*13 = n*13*y := by ac_rfl
  simp only [later,vs,Twenty.triple,select10,subsets,skipLaw,List.length_cons,List.length_nil,
    Nat.pow_zero,Nat.pow_one,Nat.one_mul,Nat.add_zero,Nat.zero_add,fail10,factors,id_eq,sched13,
    if_true,eq,Nat.mul_one,dbl,paired,total4,ordinary,doubleW,many,zeroW,
    midway,allocate,mid,times13,mul]
  rw [local_eq,local_eq,local_eq,local_eq]
  unfold combine; dsimp only; omega

end NDCSGeneral.Q3.After
