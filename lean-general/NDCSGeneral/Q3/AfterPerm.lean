import NDCSGeneral.Q3.AfterComplete

namespace NDCSGeneral.Q3.After
open Grid Twenty Pure

variable {r u v x a : Vec}

theorem members (h : Branch r u v x) : u ∈ incidences ∧ v ∈ incidences ∧ x ∈ incidences := by
  obtain ⟨F,G,M,hf,hg,rfl,rfl,rfl,_⟩ := h
  exact ⟨incidences_ok _ (hf 11) _ (hg 11), incidences_ok _ (hf 77) _ (hg 77),
    incidences_ok _ (hf 13) _ (hg 13)⟩

theorem rotate {σ : Vec → Vec} (m : σ ∈ rotations) (h : Branch r u v x) :
    Branch (σ r) (σ u) (σ v) (σ x) := by
  obtain ⟨F,G,M,hf,hg,rfl,rfl,rfl,h⟩ := h
  have opt : ∀ z ∈ options false, σ z ∈ options false := by
    simp only [rotations,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  refine ⟨fun n => σ (F n),fun n => σ (G n),M,
    fun n => opt _ (hf n),fun n => opt _ (hg n),?_⟩
  obtain ⟨a,b,c,d⟩ := h
  simp only [rotations,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨rfl,rfl,rfl,a,b,c,d⟩
  · exact ⟨rfl,rfl,rfl,a,b,d,c⟩
  · exact ⟨rfl,rfl,rfl,b,a,c,d⟩
  · exact ⟨rfl,rfl,rfl,b,a,d,c⟩
  · exact ⟨rfl,rfl,rfl,c,d,a,b⟩
  · exact ⟨rfl,rfl,rfl,c,d,b,a⟩
  · exact ⟨rfl,rfl,rfl,d,c,a,b⟩
  · exact ⟨rfl,rfl,rfl,d,c,b,a⟩

theorem forget (h : Branch r u v x) : Possible r u := by
  obtain ⟨F,G,M,f,g,e,_,_,k⟩ := h
  exact ⟨F,G,M,f,g,e,k⟩

def Relax (a u : Vec) := a.a ≤ u.a+1 ∧ a.b ≤ u.b+1 ∧ a.c ≤ u.c+1 ∧ a.d ≤ u.d+1
instance (a u : Vec) : Decidable (Relax a u) := by unfold Relax; infer_instance

theorem relax_rotate {σ : Vec → Vec} (m : σ ∈ rotations) {p q : Vec}
    (h : Relax (σ p) q) : ∃ y, σ y = q ∧ Relax p y := by
  simp only [rotations,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨id q,rfl,h.1,h.2.1,h.2.2.1,h.2.2.2⟩
  · exact ⟨swap0132 q,rfl,h.1,h.2.1,h.2.2.2,h.2.2.1⟩
  · exact ⟨swap1023 q,rfl,h.2.1,h.1,h.2.2.1,h.2.2.2⟩
  · exact ⟨swap1032 q,rfl,h.2.1,h.1,h.2.2.2,h.2.2.1⟩
  · exact ⟨swap2301 q,rfl,h.2.2.1,h.2.2.2,h.1,h.2.1⟩
  · exact ⟨swap3201 q,rfl,h.2.2.2,h.2.2.1,h.1,h.2.1⟩
  · exact ⟨swap2310 q,rfl,h.2.2.1,h.2.2.2,h.2.1,h.1⟩
  · exact ⟨swap3210 q,rfl,h.2.2.2,h.2.2.1,h.2.1,h.1⟩

theorem inc_back {σ : Vec → Vec} (m : σ ∈ rotations) (h : σ u ∈ incidences) :
    u ∈ incidences := by
  simp only [rotations,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (by decide +kernel : ∀ y ∈ incidences, id y ∈ incidences) _ h
  · exact (by decide +kernel : ∀ y ∈ incidences, swap0132 y ∈ incidences) _ h
  · exact (by decide +kernel : ∀ y ∈ incidences, swap1023 y ∈ incidences) _ h
  · exact (by decide +kernel : ∀ y ∈ incidences, swap1032 y ∈ incidences) _ h
  · exact (by decide +kernel : ∀ y ∈ incidences, swap2301 y ∈ incidences) _ h
  · exact (by decide +kernel : ∀ y ∈ incidences, swap3201 y ∈ incidences) _ h
  · exact (by decide +kernel : ∀ y ∈ incidences, swap2310 y ∈ incidences) _ h
  · exact (by decide +kernel : ∀ y ∈ incidences, swap3210 y ∈ incidences) _ h

end NDCSGeneral.Q3.After
