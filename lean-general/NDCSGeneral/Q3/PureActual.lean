import NDCSGeneral.Q3.PurePerm

namespace NDCSGeneral.Q3.Grid
open DP Sieve Three
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

theorem pure4566 : Cheap false ⟨4,5,6,6⟩ :=
  test_sound (show test false ⟨4,5,6,6⟩ ⟨100,100,90,90⟩ [6200, 4220, 2940, 1800, 1200, 600, 400, 300, 200, 100] [(1, 700), (2, 140), (3, 540), (5, 400), (6, 100), (10, 100)] 0 = true by decide +kernel)

theorem pure4655 : Cheap false ⟨4,6,5,5⟩ :=
  test_sound (show test false ⟨4,6,5,5⟩ ⟨100,83,96,96⟩ [5733, 3875, 2696, 1745, 1152, 583, 400, 300, 200, 100] [(1, 679), (2, 228), (3, 358), (4, 24), (5, 386), (6, 83), (10, 100)] 40 = true by decide +kernel)

theorem pure5555 : Cheap false ⟨5,5,5,5⟩ :=
  test_sound (show test false ⟨5,5,5,5⟩ ⟨100,100,100,100⟩ [6000, 4000, 2800, 1800, 1200, 600, 400, 300, 200, 100] [(1, 800), (2, 200), (3, 400), (5, 400), (6, 100), (10, 100)] 0 = true by decide +kernel)

theorem pure5556 : Cheap false ⟨5,5,5,6⟩ :=
  test_sound (show test false ⟨5,5,5,6⟩ ⟨100,100,102,86⟩ [6102, 4076, 2850, 1800, 1200, 600, 408, 306, 204, 102] [(1, 800), (2, 176), (3, 450), (5, 408), (6, 90), (10, 102)] 0 = true by decide +kernel)

theorem pure5666 : Cheap false ⟨5,6,6,6⟩ :=
  test_sound (show test false ⟨5,6,6,6⟩ ⟨100,100,100,100⟩ [6900, 4600, 3200, 2000, 1300, 600, 400, 300, 200, 100] [(1, 900), (2, 200), (3, 500), (5, 500), (6, 100), (10, 100)] 0 = true by decide +kernel)

theorem pure6666 : Cheap false ⟨6,6,6,6⟩ :=
  test_sound (show test false ⟨6,6,6,6⟩ ⟨100,100,100,100⟩ [7000, 4600, 3200, 2000, 1300, 600, 400, 300, 200, 100] [(1, 1000), (2, 200), (3, 500), (5, 500), (6, 100), (10, 100)] 0 = true by decide +kernel)

def smallSevenList : List Vec := [⟨4,5,6,6⟩,
  ⟨4,6,5,5⟩,
  ⟨4,6,6,6⟩,
  ⟨5,4,6,6⟩,
  ⟨5,5,4,6⟩,
  ⟨5,5,5,5⟩,
  ⟨5,5,5,6⟩,
  ⟨5,5,6,4⟩,
  ⟨5,5,6,5⟩,
  ⟨5,5,6,6⟩,
  ⟨5,6,5,5⟩,
  ⟨5,6,5,6⟩,
  ⟨5,6,6,5⟩,
  ⟨5,6,6,6⟩,
  ⟨6,4,5,5⟩,
  ⟨6,4,6,6⟩,
  ⟨6,5,5,5⟩,
  ⟨6,5,5,6⟩,
  ⟨6,5,6,5⟩,
  ⟨6,5,6,6⟩,
  ⟨6,6,4,5⟩,
  ⟨6,6,4,6⟩,
  ⟨6,6,5,4⟩,
  ⟨6,6,5,5⟩,
  ⟨6,6,5,6⟩,
  ⟨6,6,6,4⟩,
  ⟨6,6,6,5⟩,
  ⟨6,6,6,6⟩]

theorem smallSeven_blank {r : Vec} (m : r ∈ smallSevenList) : Blank r := by
  simp only [smallSevenList,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (blank_price pure4566)
  · exact (blank_price pure4655)
  · exact (blank_price pure4666)
  · exact perm1023 ⟨5,4,6,6⟩ (blank_price pure4566)
  · exact perm2301 ⟨5,5,4,6⟩ (blank_price pure4655)
  · exact (blank_price pure5555)
  · exact (blank_price pure5556)
  · exact perm3201 ⟨5,5,6,4⟩ (blank_price pure4655)
  · exact perm0132 ⟨5,5,6,5⟩ (blank_price pure5556)
  · exact (blank_price pure5566)
  · exact perm2301 ⟨5,6,5,5⟩ (blank_price pure5556)
  · exact (blank_price pure5656)
  · exact perm0132 ⟨5,6,6,5⟩ (blank_price pure5656)
  · exact (blank_price pure5666)
  · exact perm1023 ⟨6,4,5,5⟩ (blank_price pure4655)
  · exact perm1023 ⟨6,4,6,6⟩ (blank_price pure4666)
  · exact perm2310 ⟨6,5,5,5⟩ (blank_price pure5556)
  · exact perm1023 ⟨6,5,5,6⟩ (blank_price pure5656)
  · exact perm1032 ⟨6,5,6,5⟩ (blank_price pure5656)
  · exact perm1023 ⟨6,5,6,6⟩ (blank_price pure5666)
  · exact perm2301 ⟨6,6,4,5⟩ (blank_price pure4566)
  · exact perm2301 ⟨6,6,4,6⟩ (blank_price pure4666)
  · exact perm3201 ⟨6,6,5,4⟩ (blank_price pure4566)
  · exact perm2301 ⟨6,6,5,5⟩ (blank_price pure5566)
  · exact perm2301 ⟨6,6,5,6⟩ (blank_price pure5666)
  · exact perm3201 ⟨6,6,6,4⟩ (blank_price pure4666)
  · exact perm3201 ⟨6,6,6,5⟩ (blank_price pure5666)
  · exact (blank_price pure6666)

def pending : List Vec := [⟨2,4,6,6⟩,
  ⟨3,3,6,6⟩,
  ⟨3,4,5,6⟩,
  ⟨3,4,6,5⟩,
  ⟨3,4,6,6⟩,
  ⟨3,5,5,5⟩,
  ⟨3,5,6,6⟩,
  ⟨4,2,6,6⟩,
  ⟨4,3,5,6⟩,
  ⟨4,3,6,5⟩,
  ⟨4,3,6,6⟩,
  ⟨4,4,4,6⟩,
  ⟨4,4,5,5⟩,
  ⟨4,4,5,6⟩,
  ⟨4,4,6,4⟩,
  ⟨4,4,6,5⟩,
  ⟨4,4,6,6⟩,
  ⟨4,5,4,5⟩,
  ⟨4,5,5,4⟩,
  ⟨4,5,5,5⟩,
  ⟨4,5,5,6⟩,
  ⟨4,5,6,5⟩,
  ⟨4,6,4,4⟩,
  ⟨5,3,5,5⟩,
  ⟨5,3,6,6⟩,
  ⟨5,4,4,5⟩,
  ⟨5,4,5,4⟩,
  ⟨5,4,5,5⟩,
  ⟨5,4,5,6⟩,
  ⟨5,4,6,5⟩,
  ⟨5,5,3,5⟩,
  ⟨5,5,4,4⟩,
  ⟨5,5,4,5⟩,
  ⟨5,5,5,3⟩,
  ⟨5,5,5,4⟩,
  ⟨5,6,3,4⟩,
  ⟨5,6,4,3⟩,
  ⟨5,6,4,4⟩,
  ⟨5,6,4,5⟩,
  ⟨5,6,5,4⟩,
  ⟨6,4,4,4⟩,
  ⟨6,5,3,4⟩,
  ⟨6,5,4,3⟩,
  ⟨6,5,4,4⟩,
  ⟨6,5,4,5⟩,
  ⟨6,5,5,4⟩,
  ⟨6,6,2,4⟩,
  ⟨6,6,3,3⟩,
  ⟨6,6,3,4⟩,
  ⟨6,6,3,5⟩,
  ⟨6,6,4,2⟩,
  ⟨6,6,4,3⟩,
  ⟨6,6,4,4⟩,
  ⟨6,6,5,3⟩]

def nilVec : Vec := ⟨0,0,0,0⟩
def cols := nilVec :: targets false
def pts := nilVec :: spots
def cut (x y z t : Vec) : Vec :=
  ⟨6-(x.a+y.a+z.a+t.a),6-(x.b+y.b+z.b+t.b),6-(x.c+y.c+z.c+t.c),6-(x.d+y.d+z.d+t.d)⟩

theorem cut_cases : ∀ x ∈ cols, ∀ y ∈ cols, ∀ z ∈ pts, ∀ t ∈ pts,
    cut x y z t ∈ smallSevenList ∨ cut x y z t ∈ pending := by decide +kernel

theorem pending_size : ∀ x ∈ pending, x.a+x.b+x.c+x.d ≤ 20 := by decide +kernel

end NDCSGeneral.Q3.Grid
