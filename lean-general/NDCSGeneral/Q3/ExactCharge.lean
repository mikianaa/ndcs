import NDCSGeneral.Q3.NextCurve
import NDCSGeneral.Q3.FullAccount

namespace NDCSGeneral.Q3.Next
open DP Sieve Three Grid Pure Tail After
set_option maxHeartbeats 3500000
set_option maxRecDepth 12000

def saving (Q : QuoteFn) (D : Deep.Book) (t n : Nat) :=
  Deep.receipts Q (chords (heights Q) 320) D t (segment 23 n)

def ceiling (Q : QuoteFn) :=
  let F := heights Q
  weight*value result.bins (samples F) + tailRate * (F 0 + sum6 F 320) * result.st.cube

def inequality (r : Vec) (J : Choice) (w : Vec) (B : Choice) (D : Deep.Book) (t n : Nat) :=
  let Q := invoice r J w B
  weight * (weight*needed r J w B + saving Q D t n) ≤ ceiling Q

theorem necessary {r w : Vec} {J B : Choice} {D : Deep.Book} {t n : Nat}
    (p : Paid r J D t n) (g : good B) : inequality r J w B D t n := by
  let F := heights (invoice r J w B)
  have a : ConvexDown F := exact_heights ..
  have sh : Deep.Shape (samples F) :=
    ⟨by simp [samples],fun k => by rw [sample_read a,sample_read a]; exact a.2.1 k⟩
  have fit : Fits (chords F 320) (samples F) := fun k =>
    (interpolate_exact a k).trans (sample_read a k).symm
  have z := p w B g _ _ sh fit (fun k _ => Nat.le_of_eq (interpolate_exact a k).symm)
  rw [exact_moment a] at z
  exact z

def six (u v x y z t : Vec) : Choice :=
  fun n => if n=11 then u else if n=77 then v else if n=13 then x
    else if n=17 then y else if n=19 then z else t

def project (J : Choice) := six (J 11) (J 77) (J 13) (J 17) (J 19) (J 23)

theorem projected (r w : Vec) (J B : Choice) (D : Deep.Book) (t n : Nat) :
    inequality r (project J) w B D t n ↔ inequality r J w B D t n := by
  have early_same : earlyCost r w (project J) B = earlyCost r w J B := by
    simp only [earlyCost,first,early,Twenty.allocate,mid_self,project,six]
    rfl
  unfold inequality needed
  rw [early_same]
  rfl

def Charged (r : Vec) (J : Choice) :=
  Metered r J ∧ ∀ w B, good B →
    inequality r (project J) w B Stream.chart0 10 4977 ∧
      inequality r (project J) w B Deep.FurtherBookBook 10 228

theorem charged {r : Vec} {J : Choice} (full : Deep.Full r J) : Charged r J := by
  obtain ⟨F,G,M,hf,hg,rfl,k⟩ := full
  have p := metered hf hg (weighted hf hg (adaptive k))
  exact ⟨p,fun w B g => ⟨(projected ..).mpr (necessary p.1 g),
    (projected ..).mpr (necessary p.2.1 g)⟩⟩

end NDCSGeneral.Q3.Next
