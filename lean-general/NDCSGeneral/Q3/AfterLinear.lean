import NDCSGeneral.Q3.AfterLaw

namespace NDCSGeneral.Q3.After
open DP Sieve Three Grid Twenty Pure

variable {Y : Trials} {τ : Nat → Nat}

theorem normalize_den (ok : ∀ p ∈ Y, τ p = tenths policy p) :
    baseDen τ Y = 5^Y.length * den policy Y := by
  rw [←five_den]
  induction Y with
  | nil => rfl
  | cons p Y ih =>
    rw [baseDen,baseDen,ok p (by simp),ih (fun a m => ok a (by simp [m]))]

theorem separate_den (τ : Nat → Nat) (X Y : Trials) :
    baseDen τ (X++Y) = baseDen τ X * baseDen τ Y := by
  induction X with
  | nil => simp [baseDen]
  | cons p X ih => simp [baseDen,ih,Nat.mul_assoc]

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

theorem thin_plus (A B : Score) (Y : Trials) (j d : Nat) :
    thin policy (fun p i n => A p i n + B p i n) Y j d =
      thin policy A Y j d + thin policy B Y j d := by
  simpa only [Nat.one_mul] using thin_linear (τ := policy) A B 1 1 Y j d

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

end NDCSGeneral.Q3.After
