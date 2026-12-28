import NDCSGeneral.Q3.NextTail

namespace NDCSGeneral.Q3.Next
open DP Sieve Three Grid Pure Tail After
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000

open Twenty
variable {Y : Trials} {τ : Nat → Nat}

theorem normalize_den (ok : ∀ p ∈ Y, τ p = tenths policy p) :
    baseDen τ Y = 5^Y.length * den policy Y := by
  rw [←five_den]
  induction Y with
  | nil => rfl
  | cons p Y ih =>
    rw [baseDen,baseDen,ok p (by simp),ih (fun a m => ok a (by simp [m]))]

theorem normalize (ok : ∀ p ∈ Y, τ p = tenths policy p)
    (r m v : Nat) (u : Nat → Nat) (j d : Nat) :
    sift τ (score r m v τ u) Y j d = 5^Y.length *
      thin policy (fun p k n => Pure.bill r m v (scaleAt p k) (u n) (u (n*7)) (u (n*11)) (u (n*77))) Y j d := by
  rw [←five_thin]
  induction Y generalizing j d with
  | nil => rfl
  | cons p Y ih =>
    specialize ih (fun a h => ok a (List.mem_cons_of_mem _ h))
    have h := normalize_den (Y := Y) (τ := τ) (fun a l => ok a (List.mem_cons_of_mem _ l))
    rw [sift,sift,ih,ih,ih,h,five_den]
    unfold score Pure.bill Pure.pool
    simp only [ok p (by simp),tenths,scaleAt,Grid.hinge,Nat.mul_assoc]
    have e (x : Nat) : 10*(2^j*x)-5*policy p = 5*(2*(2^j*x)-policy p) := by rw [Nat.mul_sub]; omega
    simp only [e]
    grind

theorem thin_times (a : Nat) (A : Score) (Y : Trials) (j d : Nat) :
    thin policy (fun p i n => a * A p i n) Y j d = a * thin policy A Y j d := by
  simpa only [Nat.zero_mul,Nat.add_zero] using thin_linear (τ := policy) A A a 0 Y j d

theorem skip_thin (t : Nat → Nat) (H : Trials) (A : Nat → Score) (Y : Trials) (j d : Nat) :
    skipLaw t H (fun k => thin policy (A k) Y j d) =
      thin policy (fun p i n => skipLaw t H (fun k => A k p i n)) Y j d := by
  induction H generalizing A with
  | nil => simp [skipLaw]
  | cons p H ih =>
    simp only [skipLaw,ih (fun k => A (k+1)),ih A,thin_linear]

theorem subset_thin (H : Trials) (A : Trials → Trials → Score) (Y : Trials) (j d : Nat) :
    subsets H (fun T R => thin policy (A T R) Y j d) =
      thin policy (fun p i n => subsets H (fun T R => A T R p i n)) Y j d := by
  induction H generalizing A with
  | nil => simp [subsets]
  | cons p H ih =>
    simp only [subsets,ih (fun T R => A (p::T) R),ih (fun T R => A T (p::R)),thin_plus]

theorem vs_thin (w : Vec) (A : Coord → Score) (Y : Trials) (j d : Nat) :
    vs w (fun e => thin policy (A e) Y j d) =
      thin policy (fun p i n => vs w (fun e => A e p i n)) Y j d := by
  simp only [vs,thin_plus,thin_times]

theorem shift (A : Score) (Y : Trials) (j d l a : Nat) :
    thin policy A Y (j+l) (d*a) =
      thin policy (fun p i n => A p (i+l) (n*a)) Y j d := by
  induction Y generalizing j d with
  | nil => rfl
  | cons p Y ih =>
    rw [thin,thin,show d*a*p=d*p*a by ac_rfl,show j+l+1=j+1+l by omega,ih,ih,ih]

theorem transform (t : Nat → Nat) (H : Trials) (A : Score) (Y : Trials) :
    select10 t H (thin policy A Y) =
      thin policy (fun p j n => select10 t H (fun k a => A p (j+k) (n*a))) Y 0 1 := by
  unfold select10
  rw [←subset_thin (A := fun T R p j n => 5^T.length *
    skipLaw t R (fun l => A p (j+(T.length+l)) (n*factors id T)))]
  congr 1; funext T R
  rw [thin_times,←skip_thin (A := fun l p j n => A p (j+(T.length+l)) (n*factors id T))]
  simp only [←shift,Nat.zero_add,Nat.one_mul]

def later (r w : Vec) (F G : Choice) (τ : Schedules) (H : Trials) (p j n : Nat) :=
  vs w fun e => select10 (τ e) H fun k a =>
    let f := midway F G e
    Pure.bill (e r) (11-f 11) (f 77) (scaleAt p (j+k)) (f (n*a)) (f (n*a*7))
      (f (n*a*11)) (f (n*a*77))

variable {Y : Trials} {τ : Schedules} {F G : Choice} {r w : Vec}

def Common (τ : Schedules) (Y : Trials) :=
  ∀ e ∈ [Vec.a,Vec.b,Vec.c,Vec.d], ∀ p ∈ Y, τ e p = tenths policy p

theorem weights (ok : Common τ Y) (w : Vec) (X : Trials) :
    weightAt w τ (X++Y) = many (5^Y.length*den policy Y) (weightAt w τ X) := by
  simp only [weightAt,many,separate_den,normalize_den (ok Vec.a (by simp)),
    normalize_den (ok Vec.b (by simp)),normalize_den (ok Vec.c (by simp)),normalize_den (ok Vec.d (by simp))]
  congr 1 <;> ac_rfl

theorem grouped (ok : Common τ Y) (r w : Vec) (F G : Choice) (H : Trials) :
    vs w (fun e => select10 (τ e) H (sift (τ e) (localScore r F G τ e) Y)) =
      5^Y.length * thin policy (later r w F G τ H) Y 0 1 := by
  unfold later
  rw [←vs_thin (A := fun e p j n => select10 (τ e) H fun k a =>
    let f := midway F G e
    Pure.bill (e r) (11-f 11) (f 77) (scaleAt p (j+k)) (f (n*a)) (f (n*a*7))
      (f (n*a*11)) (f (n*a*77))),←vs_mul]
  have eq (e : Coord) (he : e ∈ [Vec.a,Vec.b,Vec.c,Vec.d]) :
      select10 (τ e) H (sift (τ e) (localScore r F G τ e) Y) =
        5^Y.length * thin policy (fun p j n => select10 (τ e) H fun k a =>
          let f := midway F G e
          Pure.bill (e r) (11-f 11) (f 77) (scaleAt p (j+k)) (f (n*a)) (f (n*a*7))
            (f (n*a*11)) (f (n*a*77))) Y 0 1 := by
    unfold localScore
    rw [show sift (τ e) (score (e r) (11-e (allocate F G 11)) (e (allocate F G 77))
        (τ e) (midway F G e)) Y = fun j d => _ from
      funext fun j => funext fun d => normalize (ok e he) _ _ _ _ j d, select_mul,transform]
    simp only [allocate,mid_coord e he,midway]
  simp only [vs,eq Vec.a (by simp),eq Vec.b (by simp),eq Vec.c (by simp),eq Vec.d (by simp)]

theorem combined_eq (ok : Common τ Y) (r w : Vec) (F G : Choice) (X H : Trials) :
    combined r w F G τ Y X H = 5^Y.length *
      (den policy Y * early r w F G τ X H + thin policy (later r w F G τ (X.reverse++H)) Y 0 1) := by
  induction X generalizing H with
  | nil => simp only [List.reverse_nil,List.nil_append,early,Nat.mul_zero,Nat.zero_add,combined,grouped ok]
  | cons p X ih =>
    simp only [combined,weights ok,menu_scale,subsets_mul,ih,List.reverse_cons,List.append_assoc,
      List.singleton_append,early,Nat.mul_add,←Nat.mul_assoc,Nat.add_assoc]

theorem reduced {M n : Nat} (h : Weighted r F G M) (lim : M ≤ 11+n)
    (v : ∀ e ∈ [Vec.a,Vec.b,Vec.c,Vec.d], Pure.legal (τ e) (strip 11 n))
    (X : Trials) (eq : X++Y = strip 11 n) (ok : Common τ Y) (w : Vec) :
    den policy Y * target r (allocate F G 11) (allocate F G 77) (weightAt w τ X) ≤
      den policy Y * early r w F G τ X [] + thin policy (later r w F G τ X.reverse) Y 0 1 := by
  have b := h n lim τ v X Y eq w
  rw [←eq,weights ok,target,many_vs,combined_eq ok,List.append_nil,Nat.mul_assoc] at b
  exact Nat.le_of_mul_le_mul_left b (Nat.pow_pos (by decide))

theorem law_eq (r w : Vec) (F G : Choice) (τ : Schedules) (H : Trials) (p j n : Nat) :
    later r w F G τ H p j n = chargeAt r w F G τ H n (scaleAt p j) := by
  simp only [later,chargeAt,contribution,vs,select10,←subsets_mul,←subsets_add,
    scaleAt,Pure.bill, Pure.pool,Grid.hinge,Nat.pow_add,Nat.mul_assoc,allocate,mid,midway]


end NDCSGeneral.Q3.Next
