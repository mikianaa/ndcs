import NDCSGeneral.Q3.RowSplit
import NDCSGeneral.Q3.LiveCentre

namespace NDCSGeneral.Q3.Nine
open DP Sieve Three Forward
set_option maxHeartbeats 2500000

variable {s : Family} {b z : Int} {p q N k l : Nat} {X : Trials} {τ : Nat → Nat}

theorem peel {lo hi : Nat → Nat} (cov : Covers s) (good : Good s b z)
    (lim : Bound s N) (perm : (p::X).Perm (primes 5 N)) (v : valid τ X)
    (hp : Leaf p) (one : 1 ≤ k) (pivot : mass4 s b z p + k ≤ p)
    (low : ∀ n, ¬p ∣ n → mass4 s b z n ≤ lo n)
    (high : ∀ n, ¬p ∣ n → capacity (mass4 s b z) [p] n ≤ hi n) :
    k*den τ X ≤ (k-1)*envelope τ lo X [] + envelope τ hi X [] := by
  let σ (i : Nat) := if i = p then 2*p-2*k else τ i
  have a := away perm
  have e : ∀ i ∈ X, σ i = τ i := fun i m => if_neg (Ne.symm (a i m).2)
  have h : σ p = 2*p-2*k := if_pos rfl
  have vs : valid σ (p::X) := by
    intro i m
    rcases List.mem_cons.mp m with rfl|m
    · omega
    rw [e _ m]; exact v _ m
  have g := two_levels (τ := σ) hp a low high
  have f := Nat.le_trans (reordered cov good lim perm σ vs) g
  obtain ⟨eq,x⟩ := envelope_order (v := lo) (fun _ => Nat.le_refl _) e []
  have y := (envelope_order (v := hi) (fun _ => Nat.le_refl _) e []).2
  rw [den,eq,Nat.sub_eq_zero_of_le (by omega : 2*mass4 s b z p ≤ σ p),
    Nat.zero_mul,Nat.zero_add,show 2*p-σ p=2*k by omega,show 2*k-2=2*(k-1) by omega,
    Nat.mul_assoc,Nat.mul_assoc] at f
  have := Nat.mul_le_mul_left (k-1) x
  omega

def Caps (w : Nat → Nat) (p q : Nat) :=
  w p ≤ 2 ∧ w q ≤ 2 ∧ (∀ n, ¬p ∣ n → ¬q ∣ n → w n ≤ 1) ∧
    (∀ n, ¬p ∣ n → w n ≤ 2) ∧ (∀ n, ¬q ∣ n → w n ≤ 2) ∧ ∀ n, w n ≤ 4

theorem caps_swap {w : Nat → Nat} (h : Caps w p q) : Caps w q p :=
  ⟨h.2.1,h.1,fun n a b => h.2.2.1 n b a,h.2.2.2.2.1,h.2.2.2.1,h.2.2.2.2.2⟩

theorem two_caps (cl : Clean s) (ns : NoSix s) (hp : Leaf p) (hq : Leaf q) (ne : p ≠ q)
    (ha : Tagged s b z 1 p) (hb : Tagged s b z 2 q) : Caps (mass4 s b z) p q := by
  have na (n : Nat) (d : ¬p ∣ n) (g : Tagged s b z 1 n ∨ Tagged s b z 3 n) : False :=
    d (hp.dvd_of_gcd (tagAC_inter cl ns (.inl ha) g))
  have nb (n : Nat) (d : ¬q ∣ n) (g : Tagged s b z 2 n) : False :=
    d (hq.dvd_of_gcd (tagB_inter cl ns hb g))
  have a (n : Nat) (d : ¬p ∣ n) : mass4 s b z n ≤ 2 := by
    have x : ¬Tagged s b z 1 n := fun g => na n d (.inl g)
    have y : ¬Tagged s b z 3 n := fun g => na n d (.inr g)
    by_cases u : Tagged s b z 0 n <;> by_cases v : Tagged s b z 2 n <;>
      simp [mass4,copies,count,x,y,u,v]
  have c (n : Nat) (d : ¬q ∣ n) : mass4 s b z n ≤ 2 := by
    have t : ¬Tagged s b z 2 n := nb n d
    have y : ¬Tagged s b z 3 n := fun g => nb n d (tagC_sub g)
    by_cases u : Tagged s b z 0 n <;> by_cases v : Tagged s b z 1 n <;>
      simp [mass4,copies,count,t,y,u,v]
  refine ⟨c p (fun dv => ne (leaf_eq hq hp dv).symm),a q (fun dv => ne (leaf_eq hp hq dv)),
    ?_,a,c,four s b z⟩
  intro n d f
  have x : ¬Tagged s b z 1 n := fun g => na n d (.inl g)
  have y : ¬Tagged s b z 3 n := fun g => na n d (.inr g)
  have t : ¬Tagged s b z 2 n := nb n f
  by_cases u : Tagged s b z 0 n <;> simp [mass4,copies,count,x,y,t,u]

theorem carry {w : Nat → Nat} {u v : Nat}
    (hq : Leaf q) (avoid : Avoid q X) (eq : τ q = 2*q-2*l)
    (l1 : 1 ≤ l) (l2 : l+2 ≤ q) (pivot : w q ≤ u)
    (off : ∀ n, ¬q ∣ n → w n ≤ v) (on : ∀ n, w n ≤ 2*v) :
    envelope τ w (q::X) [] ≤ (2*u-4)*den τ X +
      2*(envelope τ (fun _ => 3*v) X [] + (l-1)*envelope τ (fun _ => v) X []) := by
  have hi (n : Nat) (d : ¬q ∣ n) : capacity w [q] n ≤ 3*v :=
    Nat.le_trans (Nat.add_le_add (off n d) (on (n*q))) (by omega)
  have g := two_levels (τ := τ) (lo := fun _ => v) (hi := fun _ => 3*v) hq avoid off hi
  rw [show 2*q-τ q-2=2*(l-1) by omega,Nat.mul_assoc] at g
  have := Nat.mul_le_mul_right (den τ X) (by omega : 2*w q-τ q ≤ 2*u-4)
  omega

def Discounted (X : Trials) (p q : Nat) :=
  ∃ k l a b c, 1 ≤ k ∧ k+2 ≤ p ∧ 1 ≤ l ∧ l+2 ≤ q ∧
    Small front X 1 a ∧ Small front X 3 b ∧ Small front X 9 c ∧
    (k-1)*(b+(l-1)*a)+4000+c+(l-1)*b < 1000*(k*l)

theorem combine_cost {a b c d e f g : Nat}
    (pos : 0 < d) (x : 1000*e ≤ a*d) (y : 1000*f ≤ b*d) (z : 1000*g ≤ c*d)
    (h : (k-1)*(b+(l-1)*a)+4000+c+(l-1)*b < 1000*(k*l)) :
    (k-1)*(2*(f+(l-1)*e))+(8*d+2*(g+(l-1)*f)) < k*(2*l*d) := by
  have i := Nat.mul_lt_mul_of_pos_right h pos
  have j := Nat.mul_le_mul_left (k-1) y
  have u := Nat.mul_le_mul_left (l-1) y
  have v := Nat.mul_le_mul_left (k-1) (Nat.mul_le_mul_left (l-1) x)
  grind


theorem avoid_rest (perm : (p::q::X).Perm (primes 5 N)) : Avoid q X := by
  have nd := perm.nodup_iff.mpr (primes_nodup _ _)
  intro i e
  have a := (away perm i (List.mem_cons_of_mem q e)).1
  exact ⟨a,fun k => (List.nodup_cons.mp (List.nodup_cons.mp nd).2).1 (k.symm ▸ e)⟩

theorem exclude_two (cov : Covers s) (good : Good s b z)
    (lim : Bound s N) (perm : (p::q::X).Perm (primes 5 N)) (v : valid front X)
    (hp : Leaf p) (hq : Leaf q) (ne : p ≠ q)
    (h : Caps (mass4 s b z) p q) (price : Discounted X p q) : False := by
  obtain ⟨k,l,a,b',c,k1,k2,l1,l2,x,y,t,ineq⟩ := price
  let σ (i : Nat) := if i = q then 2*q-2*l else front i
  have avoid := avoid_rest perm
  have same : ∀ i ∈ X, σ i = front i := fun i m => if_neg (Ne.symm (avoid i m).2)
  have eq : σ q = 2*q-2*l := if_pos rfl
  have vs : valid σ (q::X) := by
    intro i m
    rcases List.mem_cons.mp m with rfl|m
    · omega
    rw [same _ m]; exact v _ m
  have small {n d : Nat} (u : Small front X n d) : Small σ X n d := by
    obtain ⟨e,g⟩ := envelope_order (v := fun _ => n) (fun _ => Nat.le_refl _) same []
    rw [Small,e]
    exact Nat.le_trans (Nat.mul_le_mul_left _ g) u
  let f := fun n => if q ∣ n then 2 else 1
  let g := fun n => if q ∣ n then 6 else 3
  obtain ⟨u,_,low,left,right,all⟩ := h
  have lower (n : Nat) (d : ¬p ∣ n) : mass4 s b z n ≤ f n := by
    unfold f; split
    · exact left n d
    exact low n d ‹_›
  have upper (n : Nat) (d : ¬p ∣ n) : capacity (mass4 s b z) [p] n ≤ g n := by
    unfold g; split
    · exact Nat.add_le_add (left n d) (all (n*p))
    next e => exact Nat.add_le_add (low n d e) (right _ (miss_mul hq hp ne.symm e))
  have pay := peel cov good lim perm vs hp k1 (by omega) lower upper
  have first := carry (u := 2) (v := 1) (w := f) hq avoid eq l1 l2
    (by unfold f; split <;> decide) (fun n d => by simp [f,d]) (fun n => by unfold f; split <;> decide)
  have second := carry (u := 6) (v := 3) (w := g) hq avoid eq l1 l2
    (by unfold g; split <;> decide) (fun n d => by simp [g,d]) (fun n => by unfold g; split <;> decide)
  rw [den,show 2*q-σ q=2*l by omega] at pay
  rw [show 2*2-4=0 by decide,Nat.zero_mul,Nat.zero_add] at first
  exact Nat.not_lt_of_ge (Nat.le_trans pay (Nat.add_le_add (Nat.mul_le_mul_left _ first) second))
    (combine_cost (den_pos (valid_cons vs)) (small x) (small y) (small t) ineq)

end NDCSGeneral.Q3.Nine
