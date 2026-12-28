import NDCSGeneral.Q3.NextExclude
import NDCSGeneral.Q3.Canonical
import NDCSGeneral.Q3.Ranges68
import NDCSGeneral.Q3.Ranges69
import NDCSGeneral.Q3.Ranges70
import NDCSGeneral.Q3.Ranges71
import NDCSGeneral.Q3.Ranges72
import NDCSGeneral.Q3.Ranges73
import NDCSGeneral.Q3.Ranges74
import NDCSGeneral.Q3.Ranges75
import NDCSGeneral.Q3.Ranges76
import NDCSGeneral.Q3.Ranges77
import NDCSGeneral.Q3.Ranges78
import NDCSGeneral.Q3.Ranges79
import NDCSGeneral.Q3.Ranges80
import NDCSGeneral.Q3.Ranges81
import NDCSGeneral.Q3.Ranges82
import NDCSGeneral.Q3.Ranges83
import NDCSGeneral.Q3.Ranges84
import NDCSGeneral.Q3.Ranges85
import NDCSGeneral.Q3.Ranges86
import NDCSGeneral.Q3.Ranges87
import NDCSGeneral.Q3.Ranges88
import NDCSGeneral.Q3.Ranges89
import NDCSGeneral.Q3.Ranges90
import NDCSGeneral.Q3.Ranges91

namespace NDCSGeneral.Q3.Ten
open Grid Twenty After
set_option maxHeartbeats 16000000
set_option maxRecDepth 36000

theorem denied246611441144 {v : Vec} (h : Branch ⟨2,4,6,6⟩ ⟨1,1,4,4⟩ v ⟨1,1,4,4⟩) :
    v ∉ blocked246611441144 := by
  intro m
  simp only [blocked246611441144,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Next.exclude Next.wide267 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide265 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide264 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide263 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide262 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide261 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide260 (by decide +kernel) (by decide +kernel) h

theorem denied246611443511 {v : Vec} (h : Branch ⟨2,4,6,6⟩ ⟨1,1,4,4⟩ v ⟨3,5,1,1⟩) :
    v ∉ blocked246611443511 := by
  intro m
  simp only [blocked246611443511,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Next.exclude Next.wide273 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide272 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide271 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide270 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide269 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide268 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide266 (by decide +kernel) (by decide +kernel) h

theorem denied246612341135 {v : Vec} (h : Branch ⟨2,4,6,6⟩ ⟨1,2,3,4⟩ v ⟨1,1,3,5⟩) :
    v ∉ blocked246612341135 := by
  intro m
  simp only [blocked246612341135,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Next.exclude Next.wide258 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide256 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide255 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide254 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide250 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide248 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide246 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide243 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide239 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide236 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide232 (by decide +kernel) (by decide +kernel) h

theorem denied246612341144 {v : Vec} (h : Branch ⟨2,4,6,6⟩ ⟨1,2,3,4⟩ v ⟨1,1,4,4⟩) :
    v ∉ blocked246612341144 := by
  intro m
  simp only [blocked246612341144,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Next.exclude Next.wide227 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide224 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide223 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide221 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide218 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide216 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide215 (by decide +kernel) (by decide +kernel) h

theorem denied246612341153 {v : Vec} (h : Branch ⟨2,4,6,6⟩ ⟨1,2,3,4⟩ v ⟨1,1,5,3⟩) :
    v ∉ blocked246612341153 := by
  intro m
  simp only [blocked246612341153,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Next.exclude Next.wide257 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide252 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide249 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide247 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide244 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide241 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide240 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide237 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide230 (by decide +kernel) (by decide +kernel) h

theorem denied246612343511 {v : Vec} (h : Branch ⟨2,4,6,6⟩ ⟨1,2,3,4⟩ v ⟨3,5,1,1⟩) :
    v ∉ blocked246612343511 := by
  intro m
  simp only [blocked246612343511,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Next.exclude Next.wide259 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide253 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide251 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide245 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide242 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide238 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide235 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide234 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide233 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide231 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide229 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide228 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide226 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide225 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide222 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide220 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide219 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide217 (by decide +kernel) (by decide +kernel) h

theorem denied246613331135 {v : Vec} (h : Branch ⟨2,4,6,6⟩ ⟨1,3,3,3⟩ v ⟨1,1,3,5⟩) :
    v ∉ blocked246613331135 := by
  intro m
  simp only [blocked246613331135,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Next.exclude Next.wide214 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide213 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide211 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide210 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide209 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide207 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide206 (by decide +kernel) (by decide +kernel) h

theorem denied246613331153 {v : Vec} (h : Branch ⟨2,4,6,6⟩ ⟨1,3,3,3⟩ v ⟨1,1,5,3⟩) :
    v ∉ blocked246613331153 := by
  intro m
  simp only [blocked246613331153,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl
  · exact Next.exclude Next.wide212 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide208 (by decide +kernel) (by decide +kernel) h

end NDCSGeneral.Q3.Ten
