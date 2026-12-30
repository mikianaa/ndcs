import NDCSGeneral.Q3.PilotRate
namespace NDCSGeneral.Q3.Eleven
open DP Sieve Three Forward Nine Ten
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000

variable {s : Family} {b : Int} {q p : Nat} {M : Trials}

theorem small_off (hit : meets s b M) (i : Nat) (hi : clear M i) :
    added s b (s.a 21) i + 1 ≤ 5 := by
  have na := hit i hi
  by_cases x : Tagged s b (s.a 21) 0 (i*7) <;>
    by_cases y : Tagged s b (s.a 21) 2 (i*7) <;>
    by_cases z : Tagged s b (s.a 21) 3 (i*7) <;> simp [added,mass4,copies,count,na,x,y,z]

theorem pilot_seven (loc : LocalData s b) (pair : Pair s b 7) (cov : Covers s)
    (a : atomsOnly M) (hit : meets s b M) (eq : [5,q,p].Perm M)
    (m : q ∈ [11,13,17,19,23]) (big : 29 ≤ p) : p ≤ upperP q := by
  have hp := a p (eq.mem_iff.mp (by simp))
  obtain ⟨N,h⟩ := s.finite
  let n := N+p
  let X := earlyPrimes++tailList n
  obtain ⟨atoms,v⟩ := peel_legal n
  have pm : p ∈ X := by
    have k : p ∈ primes 5 (11+(262133+n)) :=
      primes_mem.mpr ⟨by unfold n; omega,hp.1,hp.ordinary.1,hp.2⟩
    exact (List.mem_cons.mp ((peel_order n).mem_iff.mpr k)).resolve_left (by omega)
  have nd : (7::X).Nodup := (peel_order n).nodup_iff.mpr (primes_nodup ..)
  have out : p ∉ X.erase p := (List.nodup_cons.mp nd).2.not_mem_erase
  have lim : Bound s (11+(262133+n)) :=
    fun i z => Nat.le_trans (h i z) (by unfold n; omega)
  have perm := ((List.perm_cons_erase pm).symm.cons 7).trans (peel_order n)
  have val := pilot_valid (X := X.erase p) big (fun _ k => v _ (List.mem_of_mem_erase k))
  have star := pair_through loc.clean pair
  have pivot := (restrict_seven cov loc pair).2.2.1
  have pay := peel (lo := fun _ => 1) (hi := added s b (s.a 21)) (k := 4)
    cov (pair_good loc pair) lim perm val pair.1 (by decide)
    (by change mass4 s b (s.a 21) 7 + 4 ≤ 7; omega) star
    (fun i k => Nat.add_le_add (star i k) (Nat.le_refl _))
  let w := added s b (s.a 21)
  let u := fun i => if p ∣ i then 0 else w i
  have wide (i : Nat) : w i ≤ 5 := Nat.add_le_add_left (four s b (s.a 21) (i*7)) 1
  have low := rate_ok (M := []) (w := fun _ => 1) (c := 1) (l := 0) (closed := false)
    (by simp [atomsOnly]) atoms v (by simp) (by decide) (fun _ => Nat.le_refl _) (fun _ _ => Nat.le_refl 1)
  have early : ∀ i ∈ [5,q], i ∈ earlyPrimes := by
    intro i k
    rcases List.mem_cons.mp k with rfl|k
    · simp [earlyPrimes]
    rw [List.mem_singleton.mp k]
    exact List.mem_cons_of_mem _ m
  have high := rate_ok (M := [5,q]) (w := u) (l := 1) (c := 5) (closed := true)
    (fun _ k => atoms _ (List.mem_append_left _ (early _ k))) atoms v
    (fun _ => only_early n early) (by decide)
    (fun i => by unfold u; split; exact Nat.zero_le _; exact wide i)
    (fun i e => by
      unfold u; split
      · decide
      next d =>
        apply small_off hit
        intro j z
        have z' := eq.mem_iff.mpr z
        simp only [List.mem_cons,List.not_mem_nil,or_false] at z'
        rcases z' with rfl|rfl|rfl
        · exact e _ (by simp)
        · exact e _ (by simp)
        exact d)
  have lo := pilot_bound (w := fun _ => 1) (c := 1) hp pm out (fun _ => Nat.le_refl _) (by exact (by decide : 1 ≤ 5))
    (fun _ _ => Nat.le_refl _) low (two_prices n).1
  have hi := pilot_bound hp pm out wide (wide p)
    (u := u) (fun i d => by simp [u,d]) high (two_prices n).2
  have d := den_pos (valid_cons val)
  apply numeric m
  apply Nat.le_of_mul_le_mul_right _ d
  rw [den,show pilot p p = 10 by simp [pilot]] at pay
  rw [estimate,Nat.mul_add (2*p-12),Nat.add_mul,Nat.add_mul,
    Nat.mul_left_comm (2*p-12) 3]
  simp only [Nat.add_mul,Nat.mul_assoc] at lo hi ⊢
  unfold X at pay ⊢
  unfold w at hi
  omega

end NDCSGeneral.Q3.Eleven
