import NDCSGeneral.Q3.NextExclude
import NDCSGeneral.Q3.Canonical
import NDCSGeneral.Q3.Ranges49
import NDCSGeneral.Q3.Ranges50
import NDCSGeneral.Q3.Ranges51
import NDCSGeneral.Q3.Ranges52
import NDCSGeneral.Q3.Ranges53
import NDCSGeneral.Q3.Ranges54
import NDCSGeneral.Q3.Ranges55
import NDCSGeneral.Q3.Ranges56
import NDCSGeneral.Q3.Ranges57
import NDCSGeneral.Q3.Ranges58
import NDCSGeneral.Q3.Ranges59
import NDCSGeneral.Q3.Ranges60
import NDCSGeneral.Q3.Ranges61
import NDCSGeneral.Q3.Ranges62
import NDCSGeneral.Q3.Ranges63
import NDCSGeneral.Q3.Ranges64
import NDCSGeneral.Q3.Ranges65
import NDCSGeneral.Q3.Ranges66
import NDCSGeneral.Q3.Ranges67
import NDCSGeneral.Q3.Ranges68

namespace NDCSGeneral.Q3.Ten
open Grid Twenty After
set_option maxHeartbeats 16000000
set_option maxRecDepth 36000

theorem denied246621341135 {v : Vec} (h : Branch ⟨2,4,6,6⟩ ⟨2,1,3,4⟩ v ⟨1,1,3,5⟩) :
    v ∉ blocked246621341135 := by
  intro m
  simp only [blocked246621341135,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Next.exclude Next.wide205 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide202 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide201 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide199 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide198 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide195 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide193 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide190 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide188 (by decide +kernel) (by decide +kernel) h

theorem denied246621341144 {v : Vec} (h : Branch ⟨2,4,6,6⟩ ⟨2,1,3,4⟩ v ⟨1,1,4,4⟩) :
    v ∉ blocked246621341144 := by
  intro m
  simp only [blocked246621341144,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl
  · exact Next.exclude Next.wide176 (by decide +kernel) (by decide +kernel) h

theorem denied246621341153 {v : Vec} (h : Branch ⟨2,4,6,6⟩ ⟨2,1,3,4⟩ v ⟨1,1,5,3⟩) :
    v ∉ blocked246621341153 := by
  intro m
  simp only [blocked246621341153,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Next.exclude Next.wide203 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide200 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide197 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide194 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide191 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide189 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide186 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide184 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide182 (by decide +kernel) (by decide +kernel) h

theorem denied246621343511 {v : Vec} (h : Branch ⟨2,4,6,6⟩ ⟨2,1,3,4⟩ v ⟨3,5,1,1⟩) :
    v ∉ blocked246621343511 := by
  intro m
  simp only [blocked246621343511,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Next.exclude Next.wide204 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide196 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide192 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide187 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide185 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide183 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide181 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide180 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide179 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide178 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide177 (by decide +kernel) (by decide +kernel) h

theorem denied246622241135 {v : Vec} (h : Branch ⟨2,4,6,6⟩ ⟨2,2,2,4⟩ v ⟨1,1,3,5⟩) :
    v ∉ blocked246622241135 := by
  intro m
  simp only [blocked246622241135,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl
  · exact Next.exclude Next.wide175 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide172 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide170 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide164 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide162 (by decide +kernel) (by decide +kernel) h

theorem denied246622241144 {v : Vec} (h : Branch ⟨2,4,6,6⟩ ⟨2,2,2,4⟩ v ⟨1,1,4,4⟩) :
    v ∉ blocked246622241144 := by
  intro m
  simp only [blocked246622241144,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl
  · exact Next.exclude Next.wide165 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide158 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide155 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide151 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide149 (by decide +kernel) (by decide +kernel) h

theorem denied246622241153 {v : Vec} (h : Branch ⟨2,4,6,6⟩ ⟨2,2,2,4⟩ v ⟨1,1,5,3⟩) :
    v ∉ blocked246622241153 := by
  intro m
  simp only [blocked246622241153,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Next.exclude Next.wide173 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide171 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide169 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide167 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide163 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide160 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide157 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide153 (by decide +kernel) (by decide +kernel) h

theorem denied246622243511 {v : Vec} (h : Branch ⟨2,4,6,6⟩ ⟨2,2,2,4⟩ v ⟨3,5,1,1⟩) :
    v ∉ blocked246622243511 := by
  intro m
  simp only [blocked246622243511,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Next.exclude Next.wide174 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide168 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide166 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide161 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide159 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide156 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide154 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide152 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide150 (by decide +kernel) (by decide +kernel) h

end NDCSGeneral.Q3.Ten
