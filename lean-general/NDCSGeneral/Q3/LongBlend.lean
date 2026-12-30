import NDCSGeneral.Q3.LongMove

namespace NDCSGeneral.Q3.Wide
open DP Sieve Three Cells

def quotes (h a : Bool) (p j : Nat) :=
  35*amount h a p j j + 12*amount h a p (j+1) j + amount h a p (j+2) j

theorem blended_eq (h a : Bool) (p j : Nat) :
    blended h a p j = 4*quotes h a p j := by
  simp only [blended,first,mass,List.length_cons,List.length_nil,Nat.zero_add,Nat.add_zero,show (1:Nat)+1=2 by rfl,
    show plan 11 = 6 by decide,show plan 7 = 2 by decide,quotes]; omega

theorem amount_bound (h a : Bool) (p j i : Nat) : amount h a p j i ≤ 20*2^j := by
  have bound : bonusN h a j i ≤ 2^j := by
    unfold bonusN
    split
    · exact enough_max .. 
    split
    · exact Nat.pow_le_pow_right (by decide) (Nat.sub_le ..)
    exact Nat.zero_le _
  simp only [amount,cost]; omega

theorem quotes_bound (h a : Bool) (p j : Nat) : quotes h a p j ≤ 2*1920*2^j := by
  have x := amount_bound h a p j j
  have y := amount_bound h a p (j+1) j
  have z := amount_bound h a p (j+2) j
  rw [Nat.pow_succ] at y
  rw [Nat.pow_succ,Nat.pow_succ] at z
  unfold quotes; omega

theorem bonus_cap (p j : Nat) : quotes true true p j ≤ quotes true false p j + 192 := by
  have e (k : Nat) : amount true true p k j ≤ amount true false p k j + 4 := by
    simp only [amount,cost,bonusN,if_true,Bool.false_eq_true,if_false]; omega
  have := e j; have := e (j+1); have := e (j+2); unfold quotes; omega

theorem bins_low {j : Nat} (h : j<25) : read bins j = enough j 4 := by
  simp [DP.read,bins,h]

def item (high hit : Bool) := if high then steep else if hit then special else ordinary

theorem quotes_low (high hit : Bool) (p j : Nat) (hj : j ≤ lastBin) (h : high = true → hit = false) :
    quotes high hit p j = item high hit p j := by
  change j ≤ 22 at hj
  cases high with
  | true =>
    subst_vars
    rw [h rfl]
    simp only [quotes,amount,bonusN,if_true,Bool.false_eq_true,if_false,item,steep,bins_low (show j<25 by omega),
      bins_low (show j+1<25 by omega),bins_low (show j+2<25 by omega)]
  | false =>
    cases hit <;>
      simp [quotes,amount,bonusN,needed,item,ordinary,special,Nat.pow_succ,Nat.mul_comm] <;>
      grind

theorem same_fee (high hit : Bool) (p : Nat) (st : State) (h : high = true → hit = false) :
    fee lastBin 1920 (2*p-plan p) (quotes high hit p) st = unit p st (item high hit) := by
  have z (n : Nat) (hn : n ≤ lastBin+1) :
      dot (quotes high hit p) st.law n = dot (item high hit p) st.law n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [dot,dot,ih (by omega),quotes_low _ _ _ _ (by omega) h]
  rw [unit,fee,fee,z _ (Nat.le_refl _)]

theorem valid_plan (b n : Nat) : valid plan (strip b n) := by
  intro p h
  have := (strip_mem.mp h).2.2.1
  rw [plan]
  by_cases big : 262144 < p
  · rw [if_pos big]; exact strip_valid b n _ h
  rw [if_neg big]
  exact Nat.le_trans (Nat.add_le_add_right (Nat.min_le_left _ _) 2) (by omega)

theorem high_denom {p : Nat} (hp : Leaf p) (l : 11 < p) : 20 ≤ 2*p-plan p := by
  by_cases h : p < 3000
  · have e : (segment 11 2989).all (fun i => decide (20 ≤ 2*i-plan i)) = true := by decide +kernel
    rw [←strip_segment (by decide : 11+2989 ≤ 262144),List.all_eq_true] at e
    exact of_decide_eq_true (e p (strip_mem.mpr ⟨l,by omega,hp.1,hp.ordinary.1,hp.2⟩))
  rw [plan]
  by_cases b : p>262144
  · rw [if_pos b,sched,if_neg (by omega : ¬p≤262144)]; split <;> omega
  rw [if_neg b]
  have e : ∀ i : Nat, 3000 ≤ i → min (2*i-2) (2*i/3) ≤ 2*i-20 := by intros; omega
  simp only [if_neg (show ¬p<11 by omega),if_neg (show ¬p<19 by omega),if_neg (show ¬p<23 by omega),
    if_neg (show ¬p<43 by omega),if_neg (show ¬p<47 by omega),if_neg (show ¬p<89 by omega),
    if_neg (show ¬p<163 by omega),if_neg (show ¬p<167 by omega),if_neg (show ¬p<311 by omega),
    if_neg (show ¬p<313 by omega),if_neg (show ¬p<587 by omega),if_neg (show ¬p<599 by omega),
    if_neg (show ¬p<1093 by omega),if_neg (show ¬p<1109 by omega),if_neg (show ¬p<2011 by omega),
    if_neg (show ¬p<2039 by omega),if_neg h]
  have := e p (by omega); omega

end NDCSGeneral.Q3.Wide
