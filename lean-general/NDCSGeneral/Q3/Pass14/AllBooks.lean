import NDCSGeneral.Q3.Pass14.Sections
import NDCSGeneral.Q3.Pass14.Sec1135_0
import NDCSGeneral.Q3.Pass14.Sec1135_1
import NDCSGeneral.Q3.Pass14.Sec1135_2
import NDCSGeneral.Q3.Pass14.Sec1135_3
import NDCSGeneral.Q3.Pass14.Sec1135_4
import NDCSGeneral.Q3.Pass14.Sec1135_5
import NDCSGeneral.Q3.Pass14.Sec1144_0
import NDCSGeneral.Q3.Pass14.Sec1234_0
import NDCSGeneral.Q3.Pass14.Sec1333_0
import NDCSGeneral.Q3.Pass14.Sec2134_0
import NDCSGeneral.Q3.Pass14.Sec2224_0
import NDCSGeneral.Q3.Pass14.Sec2233_0
import NDCSGeneral.Q3.Pass14.Sec2323_0
import NDCSGeneral.Q3.Pass14.Sec2422_0
import NDCSGeneral.Q3.Pass14.Sec3133_0
import NDCSGeneral.Q3.Pass14.Sec3223_0
import NDCSGeneral.Q3.Pass14.Sec3313_0
import NDCSGeneral.Q3.Pass14.Sec3322_0
import NDCSGeneral.Q3.Pass14.Sec3412_0
import NDCSGeneral.Q3.Pass14.Sec3511_0
import NDCSGeneral.Q3.Pass14.Sec3511_1
import NDCSGeneral.Q3.Pass14.Sec4312_0
import NDCSGeneral.Q3.Pass14.Sec4411_0
import NDCSGeneral.Q3.Pass14.Sec5311_0

namespace NDCSGeneral.Q3.Fourteen
open DP Sieve Three Grid Twenty Pure Tail After Next Eleven
set_option maxHeartbeats 50000000
set_option maxRecDepth 40000
theorem book1135 (endPaid : Settled ⟨2,4,6,6⟩ lastList) : Settled ⟨2,4,6,6⟩ (book ⟨1,1,3,5⟩) := by
  have q : Settled ⟨2,4,6,6⟩ ((book ⟨1,1,3,5⟩).drop 10108) := compare_books (A := []) (by decide +kernel) settle_nil
  have q := join_sections (book ⟨1,1,3,5⟩) 9753 355 (section1135_5 endPaid) q
  have q := join_sections (book ⟨1,1,3,5⟩) 5216 4537 (section1135_4 endPaid) q
  have q := join_sections (book ⟨1,1,3,5⟩) 4215 1001 (section1135_3 endPaid) q
  have q := join_sections (book ⟨1,1,3,5⟩) 1892 2323 (section1135_2 endPaid) q
  have q := join_sections (book ⟨1,1,3,5⟩) 1081 811 (section1135_1 endPaid) q
  have q := join_sections (book ⟨1,1,3,5⟩) 0 1081 (section1135_0 endPaid) q
  rwa [List.drop_zero] at q
theorem book1144 (endPaid : Settled ⟨2,4,6,6⟩ lastList) : Settled ⟨2,4,6,6⟩ (book ⟨1,1,4,4⟩) := by
  have q : Settled ⟨2,4,6,6⟩ ((book ⟨1,1,4,4⟩).drop 877) := compare_books (A := []) (by decide +kernel) settle_nil
  have q := join_sections (book ⟨1,1,4,4⟩) 0 877 (section1144_0 endPaid) q
  rwa [List.drop_zero] at q
theorem book1153 (_endPaid : Settled ⟨2,4,6,6⟩ lastList) : Settled ⟨2,4,6,6⟩ (book ⟨1,1,5,3⟩) := by
  have q : Settled ⟨2,4,6,6⟩ ((book ⟨1,1,5,3⟩).drop 0) := compare_books (A := []) (by decide +kernel) settle_nil
  rwa [List.drop_zero] at q
theorem book1234 (endPaid : Settled ⟨2,4,6,6⟩ lastList) : Settled ⟨2,4,6,6⟩ (book ⟨1,2,3,4⟩) := by
  have q : Settled ⟨2,4,6,6⟩ ((book ⟨1,2,3,4⟩).drop 850) := compare_books (A := []) (by decide +kernel) settle_nil
  have q := join_sections (book ⟨1,2,3,4⟩) 0 850 (section1234_0 endPaid) q
  rwa [List.drop_zero] at q
theorem book1243 (_endPaid : Settled ⟨2,4,6,6⟩ lastList) : Settled ⟨2,4,6,6⟩ (book ⟨1,2,4,3⟩) := by
  have q : Settled ⟨2,4,6,6⟩ ((book ⟨1,2,4,3⟩).drop 0) := compare_books (A := []) (by decide +kernel) settle_nil
  rwa [List.drop_zero] at q
theorem book1333 (endPaid : Settled ⟨2,4,6,6⟩ lastList) : Settled ⟨2,4,6,6⟩ (book ⟨1,3,3,3⟩) := by
  have q : Settled ⟨2,4,6,6⟩ ((book ⟨1,3,3,3⟩).drop 367) := compare_books (A := []) (by decide +kernel) settle_nil
  have q := join_sections (book ⟨1,3,3,3⟩) 0 367 (section1333_0 endPaid) q
  rwa [List.drop_zero] at q
theorem book2134 (endPaid : Settled ⟨2,4,6,6⟩ lastList) : Settled ⟨2,4,6,6⟩ (book ⟨2,1,3,4⟩) := by
  have q : Settled ⟨2,4,6,6⟩ ((book ⟨2,1,3,4⟩).drop 231) := compare_books (A := []) (by decide +kernel) settle_nil
  have q := join_sections (book ⟨2,1,3,4⟩) 0 231 (section2134_0 endPaid) q
  rwa [List.drop_zero] at q
theorem book2143 (_endPaid : Settled ⟨2,4,6,6⟩ lastList) : Settled ⟨2,4,6,6⟩ (book ⟨2,1,4,3⟩) := by
  have q : Settled ⟨2,4,6,6⟩ ((book ⟨2,1,4,3⟩).drop 0) := compare_books (A := []) (by decide +kernel) settle_nil
  rwa [List.drop_zero] at q
theorem book2224 (endPaid : Settled ⟨2,4,6,6⟩ lastList) : Settled ⟨2,4,6,6⟩ (book ⟨2,2,2,4⟩) := by
  have q : Settled ⟨2,4,6,6⟩ ((book ⟨2,2,2,4⟩).drop 313) := compare_books (A := []) (by decide +kernel) settle_nil
  have q := join_sections (book ⟨2,2,2,4⟩) 0 313 (section2224_0 endPaid) q
  rwa [List.drop_zero] at q
theorem book2233 (endPaid : Settled ⟨2,4,6,6⟩ lastList) : Settled ⟨2,4,6,6⟩ (book ⟨2,2,3,3⟩) := by
  have q : Settled ⟨2,4,6,6⟩ ((book ⟨2,2,3,3⟩).drop 28) := compare_books (A := []) (by decide +kernel) settle_nil
  have q := join_sections (book ⟨2,2,3,3⟩) 0 28 (section2233_0 endPaid) q
  rwa [List.drop_zero] at q
theorem book2242 (_endPaid : Settled ⟨2,4,6,6⟩ lastList) : Settled ⟨2,4,6,6⟩ (book ⟨2,2,4,2⟩) := by
  have q : Settled ⟨2,4,6,6⟩ ((book ⟨2,2,4,2⟩).drop 0) := compare_books (A := []) (by decide +kernel) settle_nil
  rwa [List.drop_zero] at q
theorem book2323 (endPaid : Settled ⟨2,4,6,6⟩ lastList) : Settled ⟨2,4,6,6⟩ (book ⟨2,3,2,3⟩) := by
  have q : Settled ⟨2,4,6,6⟩ ((book ⟨2,3,2,3⟩).drop 311) := compare_books (A := []) (by decide +kernel) settle_nil
  have q := join_sections (book ⟨2,3,2,3⟩) 0 311 (section2323_0 endPaid) q
  rwa [List.drop_zero] at q
theorem book2332 (_endPaid : Settled ⟨2,4,6,6⟩ lastList) : Settled ⟨2,4,6,6⟩ (book ⟨2,3,3,2⟩) := by
  have q : Settled ⟨2,4,6,6⟩ ((book ⟨2,3,3,2⟩).drop 0) := compare_books (A := []) (by decide +kernel) settle_nil
  rwa [List.drop_zero] at q
theorem book2422 (endPaid : Settled ⟨2,4,6,6⟩ lastList) : Settled ⟨2,4,6,6⟩ (book ⟨2,4,2,2⟩) := by
  have q : Settled ⟨2,4,6,6⟩ ((book ⟨2,4,2,2⟩).drop 367) := compare_books (A := []) (by decide +kernel) settle_nil
  have q := join_sections (book ⟨2,4,2,2⟩) 0 367 (section2422_0 endPaid) q
  rwa [List.drop_zero] at q
theorem book3133 (endPaid : Settled ⟨2,4,6,6⟩ lastList) : Settled ⟨2,4,6,6⟩ (book ⟨3,1,3,3⟩) := by
  have q : Settled ⟨2,4,6,6⟩ ((book ⟨3,1,3,3⟩).drop 28) := compare_books (A := []) (by decide +kernel) settle_nil
  have q := join_sections (book ⟨3,1,3,3⟩) 0 28 (section3133_0 endPaid) q
  rwa [List.drop_zero] at q
theorem book3223 (endPaid : Settled ⟨2,4,6,6⟩ lastList) : Settled ⟨2,4,6,6⟩ (book ⟨3,2,2,3⟩) := by
  have q : Settled ⟨2,4,6,6⟩ ((book ⟨3,2,2,3⟩).drop 28) := compare_books (A := []) (by decide +kernel) settle_nil
  have q := join_sections (book ⟨3,2,2,3⟩) 0 28 (section3223_0 endPaid) q
  rwa [List.drop_zero] at q
theorem book3232 (_endPaid : Settled ⟨2,4,6,6⟩ lastList) : Settled ⟨2,4,6,6⟩ (book ⟨3,2,3,2⟩) := by
  have q : Settled ⟨2,4,6,6⟩ ((book ⟨3,2,3,2⟩).drop 0) := compare_books (A := []) (by decide +kernel) settle_nil
  rwa [List.drop_zero] at q
theorem book3313 (endPaid : Settled ⟨2,4,6,6⟩ lastList) : Settled ⟨2,4,6,6⟩ (book ⟨3,3,1,3⟩) := by
  have q : Settled ⟨2,4,6,6⟩ ((book ⟨3,3,1,3⟩).drop 200) := compare_books (A := []) (by decide +kernel) settle_nil
  have q := join_sections (book ⟨3,3,1,3⟩) 0 200 (section3313_0 endPaid) q
  rwa [List.drop_zero] at q
theorem book3322 (endPaid : Settled ⟨2,4,6,6⟩ lastList) : Settled ⟨2,4,6,6⟩ (book ⟨3,3,2,2⟩) := by
  have q : Settled ⟨2,4,6,6⟩ ((book ⟨3,3,2,2⟩).drop 56) := compare_books (A := []) (by decide +kernel) settle_nil
  have q := join_sections (book ⟨3,3,2,2⟩) 0 56 (section3322_0 endPaid) q
  rwa [List.drop_zero] at q
theorem book3331 (_endPaid : Settled ⟨2,4,6,6⟩ lastList) : Settled ⟨2,4,6,6⟩ (book ⟨3,3,3,1⟩) := by
  have q : Settled ⟨2,4,6,6⟩ ((book ⟨3,3,3,1⟩).drop 0) := compare_books (A := []) (by decide +kernel) settle_nil
  rwa [List.drop_zero] at q
theorem book3412 (endPaid : Settled ⟨2,4,6,6⟩ lastList) : Settled ⟨2,4,6,6⟩ (book ⟨3,4,1,2⟩) := by
  have q : Settled ⟨2,4,6,6⟩ ((book ⟨3,4,1,2⟩).drop 623) := compare_books (A := []) (by decide +kernel) settle_nil
  have q := join_sections (book ⟨3,4,1,2⟩) 0 623 (section3412_0 endPaid) q
  rwa [List.drop_zero] at q
theorem book3421 (_endPaid : Settled ⟨2,4,6,6⟩ lastList) : Settled ⟨2,4,6,6⟩ (book ⟨3,4,2,1⟩) := by
  have q : Settled ⟨2,4,6,6⟩ ((book ⟨3,4,2,1⟩).drop 0) := compare_books (A := []) (by decide +kernel) settle_nil
  rwa [List.drop_zero] at q
theorem book3511 (endPaid : Settled ⟨2,4,6,6⟩ lastList) : Settled ⟨2,4,6,6⟩ (book ⟨3,5,1,1⟩) := by
  have q : Settled ⟨2,4,6,6⟩ ((book ⟨3,5,1,1⟩).drop 1914) := compare_books (A := []) (by decide +kernel) settle_nil
  have q := join_sections (book ⟨3,5,1,1⟩) 1394 520 (section3511_1 endPaid) q
  have q := join_sections (book ⟨3,5,1,1⟩) 0 1394 (section3511_0 endPaid) q
  rwa [List.drop_zero] at q
theorem book4222 (_endPaid : Settled ⟨2,4,6,6⟩ lastList) : Settled ⟨2,4,6,6⟩ (book ⟨4,2,2,2⟩) := by
  have q : Settled ⟨2,4,6,6⟩ ((book ⟨4,2,2,2⟩).drop 0) := compare_books (A := []) (by decide +kernel) settle_nil
  rwa [List.drop_zero] at q
theorem book4312 (endPaid : Settled ⟨2,4,6,6⟩ lastList) : Settled ⟨2,4,6,6⟩ (book ⟨4,3,1,2⟩) := by
  have q : Settled ⟨2,4,6,6⟩ ((book ⟨4,3,1,2⟩).drop 117) := compare_books (A := []) (by decide +kernel) settle_nil
  have q := join_sections (book ⟨4,3,1,2⟩) 0 117 (section4312_0 endPaid) q
  rwa [List.drop_zero] at q
theorem book4321 (_endPaid : Settled ⟨2,4,6,6⟩ lastList) : Settled ⟨2,4,6,6⟩ (book ⟨4,3,2,1⟩) := by
  have q : Settled ⟨2,4,6,6⟩ ((book ⟨4,3,2,1⟩).drop 0) := compare_books (A := []) (by decide +kernel) settle_nil
  rwa [List.drop_zero] at q
theorem book4411 (endPaid : Settled ⟨2,4,6,6⟩ lastList) : Settled ⟨2,4,6,6⟩ (book ⟨4,4,1,1⟩) := by
  have q : Settled ⟨2,4,6,6⟩ ((book ⟨4,4,1,1⟩).drop 228) := compare_books (A := []) (by decide +kernel) settle_nil
  have q := join_sections (book ⟨4,4,1,1⟩) 0 228 (section4411_0 endPaid) q
  rwa [List.drop_zero] at q
theorem book5311 (endPaid : Settled ⟨2,4,6,6⟩ lastList) : Settled ⟨2,4,6,6⟩ (book ⟨5,3,1,1⟩) := by
  have q : Settled ⟨2,4,6,6⟩ ((book ⟨5,3,1,1⟩).drop 142) := compare_books (A := []) (by decide +kernel) settle_nil
  have q := join_sections (book ⟨5,3,1,1⟩) 0 142 (section5311_0 endPaid) q
  rwa [List.drop_zero] at q

theorem every_book (endPaid : Settled ⟨2,4,6,6⟩ lastList) (u : Vec) (hu : u ∈ incidences) :
    Settled ⟨2,4,6,6⟩ (book u) := by
  simp only [incidences,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact book1135 endPaid
  · exact book1144 endPaid
  · exact book1153 endPaid
  · exact book1234 endPaid
  · exact book1243 endPaid
  · exact book1333 endPaid
  · exact book2134 endPaid
  · exact book2143 endPaid
  · exact book2224 endPaid
  · exact book2233 endPaid
  · exact book2242 endPaid
  · exact book2323 endPaid
  · exact book2332 endPaid
  · exact book2422 endPaid
  · exact book3133 endPaid
  · exact book3223 endPaid
  · exact book3232 endPaid
  · exact book3313 endPaid
  · exact book3322 endPaid
  · exact book3331 endPaid
  · exact book3412 endPaid
  · exact book3421 endPaid
  · exact book3511 endPaid
  · exact book4222 endPaid
  · exact book4312 endPaid
  · exact book4321 endPaid
  · exact book4411 endPaid
  · exact book5311 endPaid

theorem no_left (endPaid : Settled ⟨2,4,6,6⟩ lastList) : Thirteen.LastPure := by
  constructor
  rintro s _ _ b _ _ _ _ _ _ _ _ _ _ ⟨u,v,x,y,z,t,_,p,d,c,_⟩
  have h := every_book endPaid u p.2.1 ⟨u,v,x,d⟩ c.1
  obtain ⟨a,e,f⟩ := c.2.2.2.2
  exact (h y z t a e f p).elim

end NDCSGeneral.Q3.Fourteen
