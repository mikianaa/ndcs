import NDCSGeneral.Q3.Bridge
import NDCSGeneral.Q3.Chunk0
import NDCSGeneral.Q3.Chunk1
import NDCSGeneral.Q3.Chunk2
import NDCSGeneral.Q3.Chunk3
import NDCSGeneral.Q3.Chunk4
import NDCSGeneral.Q3.Chunk5
import NDCSGeneral.Q3.Chunk6
import NDCSGeneral.Q3.Chunk7

namespace NDCSGeneral.Q3.DP
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

theorem chunks_pass : Checked 64 s64 z64 := by
  have h0 := checked_zero
  have h1 : Checked 1 s1 z1 := checked_next (i := 0) (by decide) h0 chunk0
  have h2 : Checked 2 s2 z2 := checked_next (i := 1) (by decide) h1 chunk1
  have h3 : Checked 3 s3 z3 := checked_next (i := 2) (by decide) h2 chunk2
  have h4 : Checked 4 s4 z4 := checked_next (i := 3) (by decide) h3 chunk3
  have h5 : Checked 5 s5 z5 := checked_next (i := 4) (by decide) h4 chunk4
  have h6 : Checked 6 s6 z6 := checked_next (i := 5) (by decide) h5 chunk5
  have h7 : Checked 7 s7 z7 := checked_next (i := 6) (by decide) h6 chunk6
  have h8 : Checked 8 s8 z8 := checked_next (i := 7) (by decide) h7 chunk7
  have h9 : Checked 9 s9 z9 := checked_next (i := 8) (by decide) h8 chunk8
  have h10 : Checked 10 s10 z10 := checked_next (i := 9) (by decide) h9 chunk9
  have h11 : Checked 11 s11 z11 := checked_next (i := 10) (by decide) h10 chunk10
  have h12 : Checked 12 s12 z12 := checked_next (i := 11) (by decide) h11 chunk11
  have h13 : Checked 13 s13 z13 := checked_next (i := 12) (by decide) h12 chunk12
  have h14 : Checked 14 s14 z14 := checked_next (i := 13) (by decide) h13 chunk13
  have h15 : Checked 15 s15 z15 := checked_next (i := 14) (by decide) h14 chunk14
  have h16 : Checked 16 s16 z16 := checked_next (i := 15) (by decide) h15 chunk15
  have h17 : Checked 17 s17 z17 := checked_next (i := 16) (by decide) h16 chunk16
  have h18 : Checked 18 s18 z18 := checked_next (i := 17) (by decide) h17 chunk17
  have h19 : Checked 19 s19 z19 := checked_next (i := 18) (by decide) h18 chunk18
  have h20 : Checked 20 s20 z20 := checked_next (i := 19) (by decide) h19 chunk19
  have h21 : Checked 21 s21 z21 := checked_next (i := 20) (by decide) h20 chunk20
  have h22 : Checked 22 s22 z22 := checked_next (i := 21) (by decide) h21 chunk21
  have h23 : Checked 23 s23 z23 := checked_next (i := 22) (by decide) h22 chunk22
  have h24 : Checked 24 s24 z24 := checked_next (i := 23) (by decide) h23 chunk23
  have h25 : Checked 25 s25 z25 := checked_next (i := 24) (by decide) h24 chunk24
  have h26 : Checked 26 s26 z26 := checked_next (i := 25) (by decide) h25 chunk25
  have h27 : Checked 27 s27 z27 := checked_next (i := 26) (by decide) h26 chunk26
  have h28 : Checked 28 s28 z28 := checked_next (i := 27) (by decide) h27 chunk27
  have h29 : Checked 29 s29 z29 := checked_next (i := 28) (by decide) h28 chunk28
  have h30 : Checked 30 s30 z30 := checked_next (i := 29) (by decide) h29 chunk29
  have h31 : Checked 31 s31 z31 := checked_next (i := 30) (by decide) h30 chunk30
  have h32 : Checked 32 s32 z32 := checked_next (i := 31) (by decide) h31 chunk31
  have h33 : Checked 33 s33 z33 := checked_next (i := 32) (by decide) h32 chunk32
  have h34 : Checked 34 s34 z34 := checked_next (i := 33) (by decide) h33 chunk33
  have h35 : Checked 35 s35 z35 := checked_next (i := 34) (by decide) h34 chunk34
  have h36 : Checked 36 s36 z36 := checked_next (i := 35) (by decide) h35 chunk35
  have h37 : Checked 37 s37 z37 := checked_next (i := 36) (by decide) h36 chunk36
  have h38 : Checked 38 s38 z38 := checked_next (i := 37) (by decide) h37 chunk37
  have h39 : Checked 39 s39 z39 := checked_next (i := 38) (by decide) h38 chunk38
  have h40 : Checked 40 s40 z40 := checked_next (i := 39) (by decide) h39 chunk39
  have h41 : Checked 41 s41 z41 := checked_next (i := 40) (by decide) h40 chunk40
  have h42 : Checked 42 s42 z42 := checked_next (i := 41) (by decide) h41 chunk41
  have h43 : Checked 43 s43 z43 := checked_next (i := 42) (by decide) h42 chunk42
  have h44 : Checked 44 s44 z44 := checked_next (i := 43) (by decide) h43 chunk43
  have h45 : Checked 45 s45 z45 := checked_next (i := 44) (by decide) h44 chunk44
  have h46 : Checked 46 s46 z46 := checked_next (i := 45) (by decide) h45 chunk45
  have h47 : Checked 47 s47 z47 := checked_next (i := 46) (by decide) h46 chunk46
  have h48 : Checked 48 s48 z48 := checked_next (i := 47) (by decide) h47 chunk47
  have h49 : Checked 49 s49 z49 := checked_next (i := 48) (by decide) h48 chunk48
  have h50 : Checked 50 s50 z50 := checked_next (i := 49) (by decide) h49 chunk49
  have h51 : Checked 51 s51 z51 := checked_next (i := 50) (by decide) h50 chunk50
  have h52 : Checked 52 s52 z52 := checked_next (i := 51) (by decide) h51 chunk51
  have h53 : Checked 53 s53 z53 := checked_next (i := 52) (by decide) h52 chunk52
  have h54 : Checked 54 s54 z54 := checked_next (i := 53) (by decide) h53 chunk53
  have h55 : Checked 55 s55 z55 := checked_next (i := 54) (by decide) h54 chunk54
  have h56 : Checked 56 s56 z56 := checked_next (i := 55) (by decide) h55 chunk55
  have h57 : Checked 57 s57 z57 := checked_next (i := 56) (by decide) h56 chunk56
  have h58 : Checked 58 s58 z58 := checked_next (i := 57) (by decide) h57 chunk57
  have h59 : Checked 59 s59 z59 := checked_next (i := 58) (by decide) h58 chunk58
  have h60 : Checked 60 s60 z60 := checked_next (i := 59) (by decide) h59 chunk59
  have h61 : Checked 61 s61 z61 := checked_next (i := 60) (by decide) h60 chunk60
  have h62 : Checked 62 s62 z62 := checked_next (i := 61) (by decide) h61 chunk61
  have h63 : Checked 63 s63 z63 := checked_next (i := 62) (by decide) h62 chunk62
  have h64 : Checked 64 s64 z64 := checked_next (i := 63) (by decide) h63 chunk63
  exact h64

end NDCSGeneral.Q3.DP
