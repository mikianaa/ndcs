import NDCSGeneral.Q3.Book34562233
import NDCSGeneral.Q3.Book34661135
import NDCSGeneral.Q3.Book34661153
import NDCSGeneral.Q3.Book34662422
import NDCSGeneral.Q3.Book34663313
import NDCSGeneral.Q3.Book34663331
import NDCSGeneral.Q3.Book34664222
import NDCSGeneral.Q3.Book34664312
import NDCSGeneral.Q3.Book34664321
import NDCSGeneral.Q3.Book35551234
import NDCSGeneral.Q3.Book35551243
import NDCSGeneral.Q3.Book35552422
import NDCSGeneral.Q3.Book35554312
import NDCSGeneral.Q3.Book35554321
import NDCSGeneral.Q3.Book44461135
import NDCSGeneral.Q3.Book44554411
import NDCSGeneral.Q3.Book44563511
import NDCSGeneral.Q3.Book44565311
import NDCSGeneral.Q3.Book45451144
import NDCSGeneral.Q3.Book45454411
import NDCSGeneral.Q3.Check3466
import NDCSGeneral.Q3.Check3555
import NDCSGeneral.Q3.Check3566
import NDCSGeneral.Q3.Check4446
import NDCSGeneral.Q3.Check4455
import NDCSGeneral.Q3.Check4456
import NDCSGeneral.Q3.Check4466
import NDCSGeneral.Q3.Check4545
import NDCSGeneral.Q3.Check4555
import NDCSGeneral.Q3.Check4556
import NDCSGeneral.Q3.Sharp34561234
import NDCSGeneral.Q3.Sharp34562134
import NDCSGeneral.Q3.Sharp34563133
import NDCSGeneral.Q3.Sharp34663412
import NDCSGeneral.Q3.Sharp34663421
import NDCSGeneral.Q3.Sharp34663511
import NDCSGeneral.Q3.Sharp34664411
import NDCSGeneral.Q3.Sharp34665311
import NDCSGeneral.Q3.Sharp35551144
import NDCSGeneral.Q3.Sharp35553412
import NDCSGeneral.Q3.Sharp35553421
import NDCSGeneral.Q3.Sharp35554411
import NDCSGeneral.Q3.Sharp44461153
import NDCSGeneral.Q3.Sharp44462422
import NDCSGeneral.Q3.Sharp44463412
import NDCSGeneral.Q3.Sharp44463421
import NDCSGeneral.Q3.Sharp44464222
import NDCSGeneral.Q3.Sharp44464312
import NDCSGeneral.Q3.Sharp44464321
import NDCSGeneral.Q3.Sharp44553511
import NDCSGeneral.Q3.Sharp44555311
import NDCSGeneral.Q3.Sharp45451135
import NDCSGeneral.Q3.Sharp45451153
import NDCSGeneral.Q3.Sharp45453511
import NDCSGeneral.Q3.Sharp45455311

namespace NDCSGeneral.Q3.Twenty
open DP Sieve Three Grid
set_option maxRecDepth 20000
set_option maxHeartbeats 10000000

def incidences : List Vec := [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,1,5,3⟩, ⟨1,2,3,4⟩, ⟨1,2,4,3⟩, ⟨1,3,3,3⟩, ⟨2,1,3,4⟩, ⟨2,1,4,3⟩, ⟨2,2,2,4⟩, ⟨2,2,3,3⟩, ⟨2,2,4,2⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨2,4,2,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨3,5,1,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩]

theorem incidences_ok : ∀ x ∈ options false, ∀ y ∈ options false,
    mid x y ∈ incidences := by decide +kernel

theorem possible_inc {r u : Vec} (h : Possible r u) : u ∈ incidences := by
  obtain ⟨F,G,M,f,g,rfl,_⟩ := h
  exact incidences_ok _ (f 11) _ (g 11)

theorem cases3456 {u : Vec} (h : Possible ⟨3,4,5,6⟩ u) :
    u ∈ [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,1,5,3⟩, ⟨1,2,4,3⟩, ⟨1,3,3,3⟩, ⟨2,1,4,3⟩, ⟨2,2,2,4⟩, ⟨2,2,4,2⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨2,4,2,2⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨3,5,1,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩] := by
  have m := possible_inc h
  simp only [incidences,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact False.elim (excluded_sharp verify3456_1234 amount3456_1234 h)
  · decide +kernel
  · decide +kernel
  · exact False.elim (excluded_sharp verify3456_2134 amount3456_2134 h)
  · decide +kernel
  · decide +kernel
  · exact False.elim (excluded_book verify3456_2233 amount3456_2233 h)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact False.elim (excluded_sharp verify3456_3133 amount3456_3133 h)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem cases3466 {u : Vec} (h : Possible ⟨3,4,6,6⟩ u) :
    False := by
  have m := possible_inc h
  simp only [incidences,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact excluded_book verify3466_1135 amount3466_1135 h
  · exact excluded cert3466_1144 h
  · exact excluded_book verify3466_1153 amount3466_1153 h
  · exact excluded cert3466_1234 h
  · exact excluded cert3466_1243 h
  · exact excluded cert3466_1333 h
  · exact excluded cert3466_2134 h
  · exact excluded cert3466_2143 h
  · exact excluded cert3466_2224 h
  · exact excluded cert3466_2233 h
  · exact excluded cert3466_2242 h
  · exact excluded cert3466_2323 h
  · exact excluded cert3466_2332 h
  · exact excluded_book verify3466_2422 amount3466_2422 h
  · exact excluded cert3466_3133 h
  · exact excluded cert3466_3223 h
  · exact excluded cert3466_3232 h
  · exact excluded_book verify3466_3313 amount3466_3313 h
  · exact excluded cert3466_3322 h
  · exact excluded_book verify3466_3331 amount3466_3331 h
  · exact excluded_sharp verify3466_3412 amount3466_3412 h
  · exact excluded_sharp verify3466_3421 amount3466_3421 h
  · exact excluded_sharp verify3466_3511 amount3466_3511 h
  · exact excluded_book verify3466_4222 amount3466_4222 h
  · exact excluded_book verify3466_4312 amount3466_4312 h
  · exact excluded_book verify3466_4321 amount3466_4321 h
  · exact excluded_sharp verify3466_4411 amount3466_4411 h
  · exact excluded_sharp verify3466_5311 amount3466_5311 h

theorem cases3555 {u : Vec} (h : Possible ⟨3,5,5,5⟩ u) :
    u ∈ [⟨1,1,3,5⟩, ⟨1,1,5,3⟩, ⟨3,5,1,1⟩, ⟨5,3,1,1⟩] := by
  have m := possible_inc h
  simp only [incidences,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · decide +kernel
  · exact False.elim (excluded_sharp verify3555_1144 amount3555_1144 h)
  · decide +kernel
  · exact False.elim (excluded_book verify3555_1234 amount3555_1234 h)
  · exact False.elim (excluded_book verify3555_1243 amount3555_1243 h)
  · exact False.elim (excluded cert3555_1333 h)
  · exact False.elim (excluded cert3555_2134 h)
  · exact False.elim (excluded cert3555_2143 h)
  · exact False.elim (excluded cert3555_2224 h)
  · exact False.elim (excluded cert3555_2233 h)
  · exact False.elim (excluded cert3555_2242 h)
  · exact False.elim (excluded cert3555_2323 h)
  · exact False.elim (excluded cert3555_2332 h)
  · exact False.elim (excluded_book verify3555_2422 amount3555_2422 h)
  · exact False.elim (excluded cert3555_3133 h)
  · exact False.elim (excluded cert3555_3223 h)
  · exact False.elim (excluded cert3555_3232 h)
  · exact False.elim (excluded cert3555_3313 h)
  · exact False.elim (excluded cert3555_3322 h)
  · exact False.elim (excluded cert3555_3331 h)
  · exact False.elim (excluded_sharp verify3555_3412 amount3555_3412 h)
  · exact False.elim (excluded_sharp verify3555_3421 amount3555_3421 h)
  · decide +kernel
  · exact False.elim (excluded cert3555_4222 h)
  · exact False.elim (excluded_book verify3555_4312 amount3555_4312 h)
  · exact False.elim (excluded_book verify3555_4321 amount3555_4321 h)
  · exact False.elim (excluded_sharp verify3555_4411 amount3555_4411 h)
  · decide +kernel

theorem cases3566 {u : Vec} (h : Possible ⟨3,5,6,6⟩ u) :
    False := by
  have m := possible_inc h
  simp only [incidences,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact excluded cert3566_1135 h
  · exact excluded cert3566_1144 h
  · exact excluded cert3566_1153 h
  · exact excluded cert3566_1234 h
  · exact excluded cert3566_1243 h
  · exact excluded cert3566_1333 h
  · exact excluded cert3566_2134 h
  · exact excluded cert3566_2143 h
  · exact excluded cert3566_2224 h
  · exact excluded cert3566_2233 h
  · exact excluded cert3566_2242 h
  · exact excluded cert3566_2323 h
  · exact excluded cert3566_2332 h
  · exact excluded cert3566_2422 h
  · exact excluded cert3566_3133 h
  · exact excluded cert3566_3223 h
  · exact excluded cert3566_3232 h
  · exact excluded cert3566_3313 h
  · exact excluded cert3566_3322 h
  · exact excluded cert3566_3331 h
  · exact excluded cert3566_3412 h
  · exact excluded cert3566_3421 h
  · exact excluded cert3566_3511 h
  · exact excluded cert3566_4222 h
  · exact excluded cert3566_4312 h
  · exact excluded cert3566_4321 h
  · exact excluded cert3566_4411 h
  · exact excluded cert3566_5311 h

theorem cases4446 {u : Vec} (h : Possible ⟨4,4,4,6⟩ u) :
    u ∈ [⟨3,5,1,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩] := by
  have m := possible_inc h
  simp only [incidences,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact False.elim (excluded_book verify4446_1135 amount4446_1135 h)
  · exact False.elim (excluded cert4446_1144 h)
  · exact False.elim (excluded_sharp verify4446_1153 amount4446_1153 h)
  · exact False.elim (excluded cert4446_1234 h)
  · exact False.elim (excluded cert4446_1243 h)
  · exact False.elim (excluded cert4446_1333 h)
  · exact False.elim (excluded cert4446_2134 h)
  · exact False.elim (excluded cert4446_2143 h)
  · exact False.elim (excluded cert4446_2224 h)
  · exact False.elim (excluded cert4446_2233 h)
  · exact False.elim (excluded cert4446_2242 h)
  · exact False.elim (excluded cert4446_2323 h)
  · exact False.elim (excluded cert4446_2332 h)
  · exact False.elim (excluded_sharp verify4446_2422 amount4446_2422 h)
  · exact False.elim (excluded cert4446_3133 h)
  · exact False.elim (excluded cert4446_3223 h)
  · exact False.elim (excluded cert4446_3232 h)
  · exact False.elim (excluded cert4446_3313 h)
  · exact False.elim (excluded cert4446_3322 h)
  · exact False.elim (excluded cert4446_3331 h)
  · exact False.elim (excluded_sharp verify4446_3412 amount4446_3412 h)
  · exact False.elim (excluded_sharp verify4446_3421 amount4446_3421 h)
  · decide +kernel
  · exact False.elim (excluded_sharp verify4446_4222 amount4446_4222 h)
  · exact False.elim (excluded_sharp verify4446_4312 amount4446_4312 h)
  · exact False.elim (excluded_sharp verify4446_4321 amount4446_4321 h)
  · decide +kernel
  · decide +kernel

theorem cases4455 {u : Vec} (h : Possible ⟨4,4,5,5⟩ u) :
    False := by
  have m := possible_inc h
  simp only [incidences,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact excluded cert4455_1135 h
  · exact excluded cert4455_1144 h
  · exact excluded cert4455_1153 h
  · exact excluded cert4455_1234 h
  · exact excluded cert4455_1243 h
  · exact excluded cert4455_1333 h
  · exact excluded cert4455_2134 h
  · exact excluded cert4455_2143 h
  · exact excluded cert4455_2224 h
  · exact excluded cert4455_2233 h
  · exact excluded cert4455_2242 h
  · exact excluded cert4455_2323 h
  · exact excluded cert4455_2332 h
  · exact excluded cert4455_2422 h
  · exact excluded cert4455_3133 h
  · exact excluded cert4455_3223 h
  · exact excluded cert4455_3232 h
  · exact excluded cert4455_3313 h
  · exact excluded cert4455_3322 h
  · exact excluded cert4455_3331 h
  · exact excluded cert4455_3412 h
  · exact excluded cert4455_3421 h
  · exact excluded_sharp verify4455_3511 amount4455_3511 h
  · exact excluded cert4455_4222 h
  · exact excluded cert4455_4312 h
  · exact excluded cert4455_4321 h
  · exact excluded_book verify4455_4411 amount4455_4411 h
  · exact excluded_sharp verify4455_5311 amount4455_5311 h

theorem cases4456 {u : Vec} (h : Possible ⟨4,4,5,6⟩ u) :
    False := by
  have m := possible_inc h
  simp only [incidences,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact excluded cert4456_1135 h
  · exact excluded cert4456_1144 h
  · exact excluded cert4456_1153 h
  · exact excluded cert4456_1234 h
  · exact excluded cert4456_1243 h
  · exact excluded cert4456_1333 h
  · exact excluded cert4456_2134 h
  · exact excluded cert4456_2143 h
  · exact excluded cert4456_2224 h
  · exact excluded cert4456_2233 h
  · exact excluded cert4456_2242 h
  · exact excluded cert4456_2323 h
  · exact excluded cert4456_2332 h
  · exact excluded cert4456_2422 h
  · exact excluded cert4456_3133 h
  · exact excluded cert4456_3223 h
  · exact excluded cert4456_3232 h
  · exact excluded cert4456_3313 h
  · exact excluded cert4456_3322 h
  · exact excluded cert4456_3331 h
  · exact excluded cert4456_3412 h
  · exact excluded cert4456_3421 h
  · exact excluded_book verify4456_3511 amount4456_3511 h
  · exact excluded cert4456_4222 h
  · exact excluded cert4456_4312 h
  · exact excluded cert4456_4321 h
  · exact excluded cert4456_4411 h
  · exact excluded_book verify4456_5311 amount4456_5311 h

theorem cases4466 {u : Vec} (h : Possible ⟨4,4,6,6⟩ u) :
    False := by
  have m := possible_inc h
  simp only [incidences,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact excluded cert4466_1135 h
  · exact excluded cert4466_1144 h
  · exact excluded cert4466_1153 h
  · exact excluded cert4466_1234 h
  · exact excluded cert4466_1243 h
  · exact excluded cert4466_1333 h
  · exact excluded cert4466_2134 h
  · exact excluded cert4466_2143 h
  · exact excluded cert4466_2224 h
  · exact excluded cert4466_2233 h
  · exact excluded cert4466_2242 h
  · exact excluded cert4466_2323 h
  · exact excluded cert4466_2332 h
  · exact excluded cert4466_2422 h
  · exact excluded cert4466_3133 h
  · exact excluded cert4466_3223 h
  · exact excluded cert4466_3232 h
  · exact excluded cert4466_3313 h
  · exact excluded cert4466_3322 h
  · exact excluded cert4466_3331 h
  · exact excluded cert4466_3412 h
  · exact excluded cert4466_3421 h
  · exact excluded cert4466_3511 h
  · exact excluded cert4466_4222 h
  · exact excluded cert4466_4312 h
  · exact excluded cert4466_4321 h
  · exact excluded cert4466_4411 h
  · exact excluded cert4466_5311 h

theorem cases4545 {u : Vec} (h : Possible ⟨4,5,4,5⟩ u) :
    False := by
  have m := possible_inc h
  simp only [incidences,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact excluded_sharp verify4545_1135 amount4545_1135 h
  · exact excluded_book verify4545_1144 amount4545_1144 h
  · exact excluded_sharp verify4545_1153 amount4545_1153 h
  · exact excluded cert4545_1234 h
  · exact excluded cert4545_1243 h
  · exact excluded cert4545_1333 h
  · exact excluded cert4545_2134 h
  · exact excluded cert4545_2143 h
  · exact excluded cert4545_2224 h
  · exact excluded cert4545_2233 h
  · exact excluded cert4545_2242 h
  · exact excluded cert4545_2323 h
  · exact excluded cert4545_2332 h
  · exact excluded cert4545_2422 h
  · exact excluded cert4545_3133 h
  · exact excluded cert4545_3223 h
  · exact excluded cert4545_3232 h
  · exact excluded cert4545_3313 h
  · exact excluded cert4545_3322 h
  · exact excluded cert4545_3331 h
  · exact excluded cert4545_3412 h
  · exact excluded cert4545_3421 h
  · exact excluded_sharp verify4545_3511 amount4545_3511 h
  · exact excluded cert4545_4222 h
  · exact excluded cert4545_4312 h
  · exact excluded cert4545_4321 h
  · exact excluded_book verify4545_4411 amount4545_4411 h
  · exact excluded_sharp verify4545_5311 amount4545_5311 h

theorem cases4555 {u : Vec} (h : Possible ⟨4,5,5,5⟩ u) :
    False := by
  have m := possible_inc h
  simp only [incidences,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact excluded cert4555_1135 h
  · exact excluded cert4555_1144 h
  · exact excluded cert4555_1153 h
  · exact excluded cert4555_1234 h
  · exact excluded cert4555_1243 h
  · exact excluded cert4555_1333 h
  · exact excluded cert4555_2134 h
  · exact excluded cert4555_2143 h
  · exact excluded cert4555_2224 h
  · exact excluded cert4555_2233 h
  · exact excluded cert4555_2242 h
  · exact excluded cert4555_2323 h
  · exact excluded cert4555_2332 h
  · exact excluded cert4555_2422 h
  · exact excluded cert4555_3133 h
  · exact excluded cert4555_3223 h
  · exact excluded cert4555_3232 h
  · exact excluded cert4555_3313 h
  · exact excluded cert4555_3322 h
  · exact excluded cert4555_3331 h
  · exact excluded cert4555_3412 h
  · exact excluded cert4555_3421 h
  · exact excluded cert4555_3511 h
  · exact excluded cert4555_4222 h
  · exact excluded cert4555_4312 h
  · exact excluded cert4555_4321 h
  · exact excluded cert4555_4411 h
  · exact excluded cert4555_5311 h

theorem cases4556 {u : Vec} (h : Possible ⟨4,5,5,6⟩ u) :
    False := by
  have m := possible_inc h
  simp only [incidences,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact excluded cert4556_1135 h
  · exact excluded cert4556_1144 h
  · exact excluded cert4556_1153 h
  · exact excluded cert4556_1234 h
  · exact excluded cert4556_1243 h
  · exact excluded cert4556_1333 h
  · exact excluded cert4556_2134 h
  · exact excluded cert4556_2143 h
  · exact excluded cert4556_2224 h
  · exact excluded cert4556_2233 h
  · exact excluded cert4556_2242 h
  · exact excluded cert4556_2323 h
  · exact excluded cert4556_2332 h
  · exact excluded cert4556_2422 h
  · exact excluded cert4556_3133 h
  · exact excluded cert4556_3223 h
  · exact excluded cert4556_3232 h
  · exact excluded cert4556_3313 h
  · exact excluded cert4556_3322 h
  · exact excluded cert4556_3331 h
  · exact excluded cert4556_3412 h
  · exact excluded cert4556_3421 h
  · exact excluded cert4556_3511 h
  · exact excluded cert4556_4222 h
  · exact excluded cert4556_4312 h
  · exact excluded cert4556_4321 h
  · exact excluded cert4556_4411 h
  · exact excluded cert4556_5311 h


end NDCSGeneral.Q3.Twenty
