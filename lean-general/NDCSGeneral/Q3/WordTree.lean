import NDCSGeneral.Q3.CertifiedWord
namespace NDCSGeneral.Q3.Eleven
open DP Sieve Three Grid Twenty Pure Tail After Next
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

structure Cut where
  a : Option Vec
  b : Option Vec
  c : Option Vec
  deriving DecidableEq

def accepts (d : Cut) (y z t : Vec) :=
  holds d.a y ∧ holds d.b z ∧ holds d.c t

abbrev Shape := Option (List (Vec × List Vec))

def child (L : List (Vec × List Vec)) (y : Vec) :=
  (L.find? (fun p => p.1 == y)).map Prod.snd

def branchZ (y : Vec) (L : List Vec) (z : Vec) : List Cut :=
  if z ∈ L then incidences.map fun t => ⟨some y,some z,some t⟩ else [⟨some y,some z,none⟩]

def branchY (L : List (Vec × List Vec)) (y : Vec) : List Cut :=
  match child L y with
  | none => [⟨some y,none,none⟩]
  | some Z => incidences.flatMap (branchZ y Z)

def leaves : Shape → List Cut
  | none => [⟨none,none,none⟩]
  | some L => incidences.flatMap (branchY L)

def selectZ (y : Vec) (L : List Vec) (z t : Vec) : Cut :=
  ⟨some y,some z,if z ∈ L then some t else none⟩

def selectY (L : List (Vec × List Vec)) (y z t : Vec) : Cut :=
  match child L y with
  | none => ⟨some y,none,none⟩
  | some Z => selectZ y Z z t

def selectCut (P : Shape) (y z t : Vec) : Cut := match P with
  | none => ⟨none,none,none⟩
  | some L => selectY L y z t

variable {y z t : Vec} {d : Cut}

theorem exact_partition (P : Shape) (hy : y ∈ incidences) (hz : z ∈ incidences)
    (ht : t ∈ incidences) :
    d ∈ leaves P ∧ accepts d y z t ↔ d = selectCut P y z t := by
  cases P with
  | none =>
    simp only [leaves,List.mem_singleton,selectCut]
    exact ⟨And.left,by rintro rfl; exact ⟨rfl,hy,hz,ht⟩⟩
  | some L =>
    constructor
    · rintro ⟨h,a⟩
      obtain ⟨i,_,m⟩ := List.mem_flatMap.mp h
      unfold branchY at m
      split at m
      · next e =>
        obtain rfl := List.mem_singleton.mp m
        have yi : y = i := a.1
        subst i
        simp only [selectCut,selectY,e]
      next Z e =>
        obtain ⟨j,_,k⟩ := List.mem_flatMap.mp m
        unfold branchZ at k
        split at k
        · next l =>
          obtain ⟨u,_,rfl⟩ := List.mem_map.mp k
          change y = i ∧ z = j ∧ t = u at a
          obtain ⟨rfl,rfl,rfl⟩ := a
          simp only [selectCut,selectY,e,selectZ,if_pos l]
        next l =>
          obtain rfl := List.mem_singleton.mp k
          change y = i ∧ z = j ∧ _ at a
          obtain ⟨rfl,rfl,_⟩ := a
          simp only [selectCut,selectY,e,selectZ,if_neg l]
    rintro rfl
    simp only [selectCut,selectY,leaves,List.mem_flatMap]
    split
    · next e => exact ⟨⟨y,hy,by simp [branchY,e]⟩,rfl,hz,ht⟩
    next Z e =>
      by_cases l : z ∈ Z
      · refine ⟨⟨y,hy,?_⟩,?_⟩
        · rw [branchY,e]
          exact List.mem_flatMap.mpr ⟨z,hz,by simp [branchZ,l,selectZ,ht]⟩
        simp [selectZ,l,accepts,holds]
      refine ⟨⟨y,hy,?_⟩,?_⟩
      · rw [branchY,e]
        exact List.mem_flatMap.mpr ⟨z,hz,by simp [branchZ,l,selectZ]⟩
      simp [selectZ,l,accepts,holds,ht]

end NDCSGeneral.Q3.Eleven
