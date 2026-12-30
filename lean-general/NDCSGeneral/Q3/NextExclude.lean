import NDCSGeneral.Q3.NextTicket

namespace NDCSGeneral.Q3.Next
open DP Sieve Three Grid Pure Tail After
set_option maxHeartbeats 3000000
set_option maxRecDepth 14000
open Twenty
def paired (r u v a b : Vec) (F G : Choice) (p j n : Nat) :=
  total4 r u v (allocate F G n) (allocate F G (n*7)) (allocate F G (n*11))
    (allocate F G (n*77)) (combine a b (scaleAt p j))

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
    thin policy (paired r u v a b F G) (strip 13 (1048563+M)) 0 1 <
      t.Z * den policy (strip 13 (1048563+M)) := by
  have z := thin_mono (τ := policy) (pair_bound (t := t) hf hg low (sound ck).2.2.1)
    (strip 13 (1048563+M)) 0 1
  rw [thin_times,thin_plus] at z
  have x := Next.quote ck hf M
  have y := Next.quote ck hg M
  omega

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
  unfold After.combine; dsimp only; omega


variable {X : Vec}
theorem menu13 (b : Vec) (low : below l v) :
    menu r u v (triple w) (sched13 b) 13 [] [] X ≤ fourMax r u l X (fee13 w b) := by
  simp only [menu,if_true]
  apply peak_upper; intro y hy
  apply peak_upper; intro z hz
  apply peak_upper; intro t ht
  have ok : LegalFees (fee13 w b) := hinge_ok (fun e => e w) (fun _ => 10) (fun e => e b)
  apply Nat.le_trans _ (upper4 (r := r) (u := u) (X := X) ok low hy hz ht)
  apply Nat.le_of_eq
  simp only [jointEntry,entry,List.length_nil,Nat.pow_zero,Nat.one_mul,skipLaw,
    Nat.add_zero,Nat.mul_one,sched13,if_true,total4,fee13,vs,Twenty.triple,Grid.hinge,Pure.bill,Pure.pool]
  simp only [Nat.mul_add]; ac_rfl

theorem legal13 {b : Vec} (small : b.a ≤ 120 ∧ b.b ≤ 120 ∧ b.c ≤ 120 ∧ b.d ≤ 120) (m : Nat) :
    Common (sched13 b) (strip 13 m) ∧
    ∀ e ∈ coords, Pure.legal (sched13 b e) (strip 11 (2+m)) := by
  have common : Common (sched13 b) (strip 13 m) := by
    intro e _ p h
    exact if_neg (Nat.ne_of_gt (strip_mem.mp h).1)
  refine ⟨common,?_⟩
  intro e he p hp
  rw [←split13,List.singleton_append] at hp
  rcases List.mem_cons.mp hp with rfl|l
  · simp only [coords,List.mem_cons,List.not_mem_nil,or_false] at he
    simp only [sched13,if_true]
    rcases he with rfl|rfl|rfl|rfl <;> omega
  rw [common e he _ l]
  have := legal 13 m p l
  unfold tenths; omega

variable {r u l v w b x : Vec} {V X : List Vec} {s t : Ticket} {Z : Nat}

theorem exclude (h : test r u l w b V X s t Z) (hv : v ∈ V) (hx : x ∈ X) : ¬Branch r u v x := by
  rintro ⟨F,G,M,hf,hg,rfl,rfl,rfl,need⟩
  simp only [test,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨small,hh⟩,hX⟩,cs⟩,ct⟩ := h
  obtain ⟨ha,hb,hc,hd,amount⟩ := hh _ hv
  have low : below l (allocate F G 77) := by
    intro e he
    simp only [coords,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl|rfl <;> assumption
  obtain ⟨cm,valid⟩ := legal13 small (1048563+M)
  have a := reduced (weighted hf hg (adaptive need)) (by omega) valid _ (split13 _) cm (Twenty.triple w)
  let Y := strip 13 (1048563+M)
  have fee : early r (Twenty.triple w) F G (sched13 b) [13] [] + s.Z + t.Z ≤ Z := by
    apply Nat.le_trans _ (hX _ hx)
    simp only [early,subsets,Nat.add_zero]
    have eq : weightAt (Twenty.triple w) (sched13 b) [] = Twenty.triple w := by simp [weightAt,baseDen]
    rw [eq]
    exact Nat.add_le_add (Nat.add_le_add (menu13 (r := r) (u := allocate F G 11) (X := allocate F G 13) (w := w) b low) (Nat.le_refl _)) (Nat.le_refl _)
  have cut := Nat.mul_le_mul_left (den policy Y) (Nat.le_trans fee amount)
  have left := pair_price hf hg low cs M
  have right := pair_price (F := times13 F) (G := times13 G) (fun n => hf _) (fun n => hg _) low ct M
  have eq : later r (Twenty.triple w) F G (sched13 b) [13].reverse =
      fun p j n => paired r (allocate F G 11) (allocate F G 77) (ordinary w b) (doubleW w) F G p j n +
      paired r (allocate F G 11) (allocate F G 77) zeroW (doubleW w) (times13 F) (times13 G) p j n :=
    funext fun p => funext fun j => funext fun n => later13 r w b F G p j n
  rw [eq,thin_plus] at a
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_comm _ s.Z,Nat.mul_comm _ t.Z] at cut
  unfold Y at cut
  omega


end NDCSGeneral.Q3.Next
