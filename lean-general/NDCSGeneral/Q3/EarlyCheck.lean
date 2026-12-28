import NDCSGeneral.Q3.CertifiedWord

namespace NDCSGeneral.Q3.Eleven
open DP Sieve Three Grid Twenty Pure Tail After Next
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

def earlyTest (r u v w : Vec) (τ : Schedules) (p : Nat) (a : Option Vec) (T R : Trials) (n : Nat) :=
  let check := fun X => (options false).all fun Y => (options false).all fun Z =>
    (options false).all fun S => decide (immediate r u v w τ p T R X Y Z S ≤ n)
  match a with
  | some x => if T = [] then check x else (options false).all check
  | none => (options false).all check

theorem early_test {r u v w : Vec} {τ : Schedules} {p : Nat} {a : Option Vec}
    {T R : Trials} {n : Nat} (h : earlyTest r u v w τ p a T R n) :
    quoteEarly r u v w τ p a T R ≤ n := by
  cases a <;> simp only [earlyTest,quoteEarly] at h ⊢
  · simp only [List.all_eq_true,decide_eq_true_eq] at h
    exact peak_upper (fun _ x => peak_upper (fun _ y => peak_upper (fun _ z =>
      peak_upper (fun _ s => h _ x _ y _ z _ s))))
  split at h <;> rename_i k
  · rw [if_pos k]
    simp only [List.all_eq_true,decide_eq_true_eq] at h
    exact peak_upper (fun _ y => peak_upper (fun _ z => peak_upper (fun _ s => h _ y _ z _ s)))
  rw [if_neg k]
  simp only [List.all_eq_true,decide_eq_true_eq] at h
  exact peak_upper (fun _ x => peak_upper (fun _ y => peak_upper (fun _ z =>
      peak_upper (fun _ s => h _ x _ y _ z _ s))))

end NDCSGeneral.Q3.Eleven
