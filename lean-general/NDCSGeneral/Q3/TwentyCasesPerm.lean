import NDCSGeneral.Q3.TwentyCases

namespace NDCSGeneral.Q3.Twenty
open DP Sieve Three Grid
set_option maxRecDepth 20000
set_option maxHeartbeats 10000000

theorem permute0132 {r u : Vec} (h : Possible r u) : Possible (swap0132 r) (swap0132 u) := by
  have e : ∀ x ∈ options false, swap0132 x ∈ options false := by decide +kernel
  obtain ⟨F,G,M,f,g,rfl,a,b,c,d⟩ := h
  exact ⟨fun i => swap0132 (F i),fun i => swap0132 (G i),M,
    fun i => e _ (f i),fun i => e _ (g i),rfl,a,b,d,c⟩

theorem permute1023 {r u : Vec} (h : Possible r u) : Possible (swap1023 r) (swap1023 u) := by
  have e : ∀ x ∈ options false, swap1023 x ∈ options false := by decide +kernel
  obtain ⟨F,G,M,f,g,rfl,a,b,c,d⟩ := h
  exact ⟨fun i => swap1023 (F i),fun i => swap1023 (G i),M,
    fun i => e _ (f i),fun i => e _ (g i),rfl,b,a,c,d⟩

theorem permute1032 {r u : Vec} (h : Possible r u) : Possible (swap1032 r) (swap1032 u) := by
  have e : ∀ x ∈ options false, swap1032 x ∈ options false := by decide +kernel
  obtain ⟨F,G,M,f,g,rfl,a,b,c,d⟩ := h
  exact ⟨fun i => swap1032 (F i),fun i => swap1032 (G i),M,
    fun i => e _ (f i),fun i => e _ (g i),rfl,b,a,d,c⟩

theorem permute2301 {r u : Vec} (h : Possible r u) : Possible (swap2301 r) (swap2301 u) := by
  have e : ∀ x ∈ options false, swap2301 x ∈ options false := by decide +kernel
  obtain ⟨F,G,M,f,g,rfl,a,b,c,d⟩ := h
  exact ⟨fun i => swap2301 (F i),fun i => swap2301 (G i),M,
    fun i => e _ (f i),fun i => e _ (g i),rfl,c,d,a,b⟩

theorem permute2310 {r u : Vec} (h : Possible r u) : Possible (swap2310 r) (swap2310 u) := by
  have e : ∀ x ∈ options false, swap2310 x ∈ options false := by decide +kernel
  obtain ⟨F,G,M,f,g,rfl,a,b,c,d⟩ := h
  exact ⟨fun i => swap2310 (F i),fun i => swap2310 (G i),M,
    fun i => e _ (f i),fun i => e _ (g i),rfl,c,d,b,a⟩

theorem permute3201 {r u : Vec} (h : Possible r u) : Possible (swap3201 r) (swap3201 u) := by
  have e : ∀ x ∈ options false, swap3201 x ∈ options false := by decide +kernel
  obtain ⟨F,G,M,f,g,rfl,a,b,c,d⟩ := h
  exact ⟨fun i => swap3201 (F i),fun i => swap3201 (G i),M,
    fun i => e _ (f i),fun i => e _ (g i),rfl,d,c,a,b⟩

theorem permute3210 {r u : Vec} (h : Possible r u) : Possible (swap3210 r) (swap3210 u) := by
  have e : ∀ x ∈ options false, swap3210 x ∈ options false := by decide +kernel
  obtain ⟨F,G,M,f,g,rfl,a,b,c,d⟩ := h
  exact ⟨fun i => swap3210 (F i),fun i => swap3210 (G i),M,
    fun i => e _ (f i),fun i => e _ (g i),rfl,d,c,b,a⟩

def lastSeven : List Vec := [⟨2,4,6,6⟩, ⟨3,3,6,6⟩, ⟨3,4,5,6⟩, ⟨3,4,6,5⟩, ⟨3,5,5,5⟩, ⟨4,2,6,6⟩, ⟨4,3,5,6⟩, ⟨4,3,6,5⟩, ⟨4,4,4,6⟩, ⟨4,4,6,4⟩, ⟨4,6,4,4⟩, ⟨5,3,5,5⟩, ⟨5,5,3,5⟩, ⟨5,5,5,3⟩, ⟨5,6,3,4⟩, ⟨5,6,4,3⟩, ⟨6,4,4,4⟩, ⟨6,5,3,4⟩, ⟨6,5,4,3⟩, ⟨6,6,2,4⟩, ⟨6,6,3,3⟩, ⟨6,6,4,2⟩]

def residual (r u : Vec) : Prop :=
  (r = ⟨2,4,6,6⟩ ∧ u ∈ [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,1,5,3⟩, ⟨1,2,3,4⟩, ⟨1,2,4,3⟩, ⟨1,3,3,3⟩, ⟨2,1,3,4⟩, ⟨2,1,4,3⟩, ⟨2,2,2,4⟩, ⟨2,2,3,3⟩, ⟨2,2,4,2⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨2,4,2,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨3,5,1,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩]) ∨
  (r = ⟨3,3,6,6⟩ ∧ u ∈ [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,1,5,3⟩, ⟨1,2,3,4⟩, ⟨1,2,4,3⟩, ⟨1,3,3,3⟩, ⟨2,1,3,4⟩, ⟨2,1,4,3⟩, ⟨2,2,2,4⟩, ⟨2,2,3,3⟩, ⟨2,2,4,2⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨2,4,2,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨3,5,1,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩]) ∨
  (r = ⟨3,4,5,6⟩ ∧ u ∈ [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,1,5,3⟩, ⟨1,2,4,3⟩, ⟨1,3,3,3⟩, ⟨2,1,4,3⟩, ⟨2,2,2,4⟩, ⟨2,2,4,2⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨2,4,2,2⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨3,5,1,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩]) ∨
  (r = ⟨3,5,5,5⟩ ∧ u ∈ [⟨1,1,3,5⟩, ⟨1,1,5,3⟩, ⟨3,5,1,1⟩, ⟨5,3,1,1⟩]) ∨
  (r = ⟨4,4,4,6⟩ ∧ u ∈ [⟨3,5,1,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩])

def rotations : List (Vec → Vec) := [id, swap0132, swap1023, swap1032, swap2301, swap2310, swap3201, swap3210]

def Remaining (r u : Vec) :=
  r ∈ lastSeven ∧ ∃ σ ∈ rotations, residual (σ r) (σ u)

theorem last_size : ∀ r ∈ lastSeven, r.a+r.b+r.c+r.d = 18 := by decide +kernel

theorem restrict_grid {r u : Vec} (m : r ∈ pending) (h : Possible r u) : Remaining r u := by
  simp only [pending,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨by decide +kernel,id,by simp [rotations],?_⟩
    unfold residual
    left; exact ⟨rfl,possible_inc h⟩
  · refine ⟨by decide +kernel,id,by simp [rotations],?_⟩
    unfold residual
    right; left; exact ⟨rfl,possible_inc h⟩
  · refine ⟨by decide +kernel,id,by simp [rotations],?_⟩
    unfold residual
    right; right; left; exact ⟨rfl,cases3456 h⟩
  · refine ⟨by decide +kernel,swap0132,by simp [rotations],?_⟩
    unfold residual
    right; right; left; exact ⟨rfl,cases3456 (permute0132 h)⟩
  · exact False.elim (cases3466 h)
  · refine ⟨by decide +kernel,id,by simp [rotations],?_⟩
    unfold residual
    right; right; right; left; exact ⟨rfl,cases3555 h⟩
  · exact False.elim (cases3566 h)
  · refine ⟨by decide +kernel,swap1023,by simp [rotations],?_⟩
    unfold residual
    left; exact ⟨rfl,possible_inc (permute1023 h)⟩
  · refine ⟨by decide +kernel,swap1023,by simp [rotations],?_⟩
    unfold residual
    right; right; left; exact ⟨rfl,cases3456 (permute1023 h)⟩
  · refine ⟨by decide +kernel,swap1032,by simp [rotations],?_⟩
    unfold residual
    right; right; left; exact ⟨rfl,cases3456 (permute1032 h)⟩
  · exact False.elim (cases3466 (permute1023 h))
  · refine ⟨by decide +kernel,id,by simp [rotations],?_⟩
    unfold residual
    right; right; right; right; exact ⟨rfl,cases4446 h⟩
  · exact False.elim (cases4455 h)
  · exact False.elim (cases4456 h)
  · refine ⟨by decide +kernel,swap0132,by simp [rotations],?_⟩
    unfold residual
    right; right; right; right; exact ⟨rfl,cases4446 (permute0132 h)⟩
  · exact False.elim (cases4456 (permute0132 h))
  · exact False.elim (cases4466 h)
  · exact False.elim (cases4545 h)
  · exact False.elim (cases4545 (permute0132 h))
  · exact False.elim (cases4555 h)
  · exact False.elim (cases4556 h)
  · exact False.elim (cases4556 (permute0132 h))
  · refine ⟨by decide +kernel,swap2301,by simp [rotations],?_⟩
    unfold residual
    right; right; right; right; exact ⟨rfl,cases4446 (permute2301 h)⟩
  · refine ⟨by decide +kernel,swap1023,by simp [rotations],?_⟩
    unfold residual
    right; right; right; left; exact ⟨rfl,cases3555 (permute1023 h)⟩
  · exact False.elim (cases3566 (permute1023 h))
  · exact False.elim (cases4545 (permute1023 h))
  · exact False.elim (cases4545 (permute1032 h))
  · exact False.elim (cases4555 (permute1023 h))
  · exact False.elim (cases4556 (permute1023 h))
  · exact False.elim (cases4556 (permute1032 h))
  · refine ⟨by decide +kernel,swap2301,by simp [rotations],?_⟩
    unfold residual
    right; right; right; left; exact ⟨rfl,cases3555 (permute2301 h)⟩
  · exact False.elim (cases4455 (permute2301 h))
  · exact False.elim (cases4555 (permute2301 h))
  · refine ⟨by decide +kernel,swap3201,by simp [rotations],?_⟩
    unfold residual
    right; right; right; left; exact ⟨rfl,cases3555 (permute3201 h)⟩
  · exact False.elim (cases4555 (permute3201 h))
  · refine ⟨by decide +kernel,swap2301,by simp [rotations],?_⟩
    unfold residual
    right; right; left; exact ⟨rfl,cases3456 (permute2301 h)⟩
  · refine ⟨by decide +kernel,swap3201,by simp [rotations],?_⟩
    unfold residual
    right; right; left; exact ⟨rfl,cases3456 (permute3201 h)⟩
  · exact False.elim (cases4456 (permute2301 h))
  · exact False.elim (cases4556 (permute2301 h))
  · exact False.elim (cases4556 (permute3201 h))
  · refine ⟨by decide +kernel,swap2310,by simp [rotations],?_⟩
    unfold residual
    right; right; right; right; exact ⟨rfl,cases4446 (permute2310 h)⟩
  · refine ⟨by decide +kernel,swap2310,by simp [rotations],?_⟩
    unfold residual
    right; right; left; exact ⟨rfl,cases3456 (permute2310 h)⟩
  · refine ⟨by decide +kernel,swap3210,by simp [rotations],?_⟩
    unfold residual
    right; right; left; exact ⟨rfl,cases3456 (permute3210 h)⟩
  · exact False.elim (cases4456 (permute2310 h))
  · exact False.elim (cases4556 (permute2310 h))
  · exact False.elim (cases4556 (permute3210 h))
  · refine ⟨by decide +kernel,swap2301,by simp [rotations],?_⟩
    unfold residual
    left; exact ⟨rfl,possible_inc (permute2301 h)⟩
  · refine ⟨by decide +kernel,swap2301,by simp [rotations],?_⟩
    unfold residual
    right; left; exact ⟨rfl,possible_inc (permute2301 h)⟩
  · exact False.elim (cases3466 (permute2301 h))
  · exact False.elim (cases3566 (permute2301 h))
  · refine ⟨by decide +kernel,swap3201,by simp [rotations],?_⟩
    unfold residual
    left; exact ⟨rfl,possible_inc (permute3201 h)⟩
  · exact False.elim (cases3466 (permute3201 h))
  · exact False.elim (cases4466 (permute2301 h))
  · exact False.elim (cases3566 (permute3201 h))

end NDCSGeneral.Q3.Twenty
