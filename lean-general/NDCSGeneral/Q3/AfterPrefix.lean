import NDCSGeneral.Q3.AfterLinear

namespace NDCSGeneral.Q3.After
open DP Sieve Three Grid Twenty Pure

def many (a : Nat) (v : Vec) : Vec := ⟨a*v.a,a*v.b,a*v.c,a*v.d⟩
theorem many_vs (a : Nat) (v : Vec) (g : Coord → Nat) :
    vs (many a v) g = a*vs v g := by simp only [many,vs,Nat.mul_add,Nat.mul_assoc]

theorem peak_scale (a : Nat) (f : Vec → Nat) :
    peak (fun x => a*f x) = a*peak f := by
  suffices ∀ L : List Vec, ∀ n,
      (L.map fun x => a*f x).foldl max (a*n) = a*(L.map f).foldl max n from
    by simpa only [Nat.mul_zero] using this (options false) 0
  intro L
  induction L with
  | nil => intro n; rfl
  | cons x L ih =>
    intro n
    simp only [List.map_cons,List.foldl_cons]
    rcases Nat.le_total n (f x) with h|h
    · rw [Nat.max_eq_right h,Nat.max_eq_right (Nat.mul_le_mul_left _ h),ih]
    rw [Nat.max_eq_left h,Nat.max_eq_left (Nat.mul_le_mul_left _ h),ih]

theorem menu_scale (a : Nat) (r u v w : Vec) (τ : Schedules) (p : Nat) (T R : Trials) (x : Vec) :
    menu r u v (many a w) τ p T R x = a*menu r u v w τ p T R x := by
  simp only [menu,jointEntry,many_vs,peak_scale]
  split <;> rfl

def early (r w : Vec) (F G : Choice) (τ : Schedules) : Trials → Trials → Nat
  | [], _ => 0
  | p::X, H =>
    subsets H (fun T R => menu r (allocate F G 11) (allocate F G 77)
      (weightAt w τ X) τ p T R (allocate F G p)) + early r w F G τ X (p::H)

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
    (v : ∀ e ∈ [Vec.a,Vec.b,Vec.c,Vec.d], legal (τ e) (strip 11 n))
    (X : Trials) (eq : X++Y = strip 11 n) (ok : Common τ Y) (w : Vec) :
    den policy Y * target r (allocate F G 11) (allocate F G 77) (weightAt w τ X) ≤
      den policy Y * early r w F G τ X [] + thin policy (later r w F G τ X.reverse) Y 0 1 := by
  have b := h n lim τ v X Y eq w
  rw [←eq,weights ok,target,many_vs,combined_eq ok,List.append_nil,Nat.mul_assoc] at b
  exact Nat.le_of_mul_le_mul_left b (Nat.pow_pos (by decide))

end NDCSGeneral.Q3.After
