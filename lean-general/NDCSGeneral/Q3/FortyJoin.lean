import NDCSGeneral.Q3.FortyPart0
import NDCSGeneral.Q3.FortyPart1
import NDCSGeneral.Q3.FortyPart2
import NDCSGeneral.Q3.FortyPart3
import NDCSGeneral.Q3.FortyPart4
import NDCSGeneral.Q3.FortyPart5
import NDCSGeneral.Q3.FortyPart6
import NDCSGeneral.Q3.FortyPart7
import NDCSGeneral.Q3.FortyPart8
import NDCSGeneral.Q3.FortyPart9
import NDCSGeneral.Q3.FortyPart10
import NDCSGeneral.Q3.FortyPart11
import NDCSGeneral.Q3.FortyPart12
import NDCSGeneral.Q3.FortyPart13
import NDCSGeneral.Q3.FortyPart14
import NDCSGeneral.Q3.FortyPart15

namespace NDCSGeneral.Q3.Forward
open DP Sieve Three Twenty

theorem extend40 {b : Nat} (n : Nat) {a v : State} {c d e : Nat} (lim : 11+b+n ≤ 262144)
    (h : audit40 (strip 11 b) state0 = (c,a))
    (step : audit40 (segment (11+b) n) a = (d,v)) (eq : c+d=e) :
    audit40 (strip 11 (b+n)) state0 = (e,v) := by
  rw [strip_add,strip_segment lim]
  unfold audit40 at *
  rw [run_join,h]
  dsimp only
  rw [step,eq]

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
theorem forty_run : audit40 route state0 = (cost128,state128) := by
  have h0 : audit40 (strip 11 0) state0 = (cost0,state0) := rfl
  have h1 := extend40 (e := cost1) 2037 (by decide) h0 largeBlock0 (by decide)
  have h2 := extend40 (e := cost2) 2048 (by decide) h1 largeBlock1 (by decide)
  have h3 := extend40 (e := cost3) 2048 (by decide) h2 largeBlock2 (by decide)
  have h4 := extend40 (e := cost4) 2048 (by decide) h3 largeBlock3 (by decide)
  have h5 := extend40 (e := cost5) 2048 (by decide) h4 largeBlock4 (by decide)
  have h6 := extend40 (e := cost6) 2048 (by decide) h5 largeBlock5 (by decide)
  have h7 := extend40 (e := cost7) 2048 (by decide) h6 largeBlock6 (by decide)
  have h8 := extend40 (e := cost8) 2048 (by decide) h7 largeBlock7 (by decide)
  have h9 := extend40 (e := cost9) 2048 (by decide) h8 largeBlock8 (by decide)
  have h10 := extend40 (e := cost10) 2048 (by decide) h9 largeBlock9 (by decide)
  have h11 := extend40 (e := cost11) 2048 (by decide) h10 largeBlock10 (by decide)
  have h12 := extend40 (e := cost12) 2048 (by decide) h11 largeBlock11 (by decide)
  have h13 := extend40 (e := cost13) 2048 (by decide) h12 largeBlock12 (by decide)
  have h14 := extend40 (e := cost14) 2048 (by decide) h13 largeBlock13 (by decide)
  have h15 := extend40 (e := cost15) 2048 (by decide) h14 largeBlock14 (by decide)
  have h16 := extend40 (e := cost16) 2048 (by decide) h15 largeBlock15 (by decide)
  have h17 := extend40 (e := cost17) 2048 (by decide) h16 largeBlock16 (by decide)
  have h18 := extend40 (e := cost18) 2048 (by decide) h17 largeBlock17 (by decide)
  have h19 := extend40 (e := cost19) 2048 (by decide) h18 largeBlock18 (by decide)
  have h20 := extend40 (e := cost20) 2048 (by decide) h19 largeBlock19 (by decide)
  have h21 := extend40 (e := cost21) 2048 (by decide) h20 largeBlock20 (by decide)
  have h22 := extend40 (e := cost22) 2048 (by decide) h21 largeBlock21 (by decide)
  have h23 := extend40 (e := cost23) 2048 (by decide) h22 largeBlock22 (by decide)
  have h24 := extend40 (e := cost24) 2048 (by decide) h23 largeBlock23 (by decide)
  have h25 := extend40 (e := cost25) 2048 (by decide) h24 largeBlock24 (by decide)
  have h26 := extend40 (e := cost26) 2048 (by decide) h25 largeBlock25 (by decide)
  have h27 := extend40 (e := cost27) 2048 (by decide) h26 largeBlock26 (by decide)
  have h28 := extend40 (e := cost28) 2048 (by decide) h27 largeBlock27 (by decide)
  have h29 := extend40 (e := cost29) 2048 (by decide) h28 largeBlock28 (by decide)
  have h30 := extend40 (e := cost30) 2048 (by decide) h29 largeBlock29 (by decide)
  have h31 := extend40 (e := cost31) 2048 (by decide) h30 largeBlock30 (by decide)
  have h32 := extend40 (e := cost32) 2048 (by decide) h31 largeBlock31 (by decide)
  have h33 := extend40 (e := cost33) 2048 (by decide) h32 largeBlock32 (by decide)
  have h34 := extend40 (e := cost34) 2048 (by decide) h33 largeBlock33 (by decide)
  have h35 := extend40 (e := cost35) 2048 (by decide) h34 largeBlock34 (by decide)
  have h36 := extend40 (e := cost36) 2048 (by decide) h35 largeBlock35 (by decide)
  have h37 := extend40 (e := cost37) 2048 (by decide) h36 largeBlock36 (by decide)
  have h38 := extend40 (e := cost38) 2048 (by decide) h37 largeBlock37 (by decide)
  have h39 := extend40 (e := cost39) 2048 (by decide) h38 largeBlock38 (by decide)
  have h40 := extend40 (e := cost40) 2048 (by decide) h39 largeBlock39 (by decide)
  have h41 := extend40 (e := cost41) 2048 (by decide) h40 largeBlock40 (by decide)
  have h42 := extend40 (e := cost42) 2048 (by decide) h41 largeBlock41 (by decide)
  have h43 := extend40 (e := cost43) 2048 (by decide) h42 largeBlock42 (by decide)
  have h44 := extend40 (e := cost44) 2048 (by decide) h43 largeBlock43 (by decide)
  have h45 := extend40 (e := cost45) 2048 (by decide) h44 largeBlock44 (by decide)
  have h46 := extend40 (e := cost46) 2048 (by decide) h45 largeBlock45 (by decide)
  have h47 := extend40 (e := cost47) 2048 (by decide) h46 largeBlock46 (by decide)
  have h48 := extend40 (e := cost48) 2048 (by decide) h47 largeBlock47 (by decide)
  have h49 := extend40 (e := cost49) 2048 (by decide) h48 largeBlock48 (by decide)
  have h50 := extend40 (e := cost50) 2048 (by decide) h49 largeBlock49 (by decide)
  have h51 := extend40 (e := cost51) 2048 (by decide) h50 largeBlock50 (by decide)
  have h52 := extend40 (e := cost52) 2048 (by decide) h51 largeBlock51 (by decide)
  have h53 := extend40 (e := cost53) 2048 (by decide) h52 largeBlock52 (by decide)
  have h54 := extend40 (e := cost54) 2048 (by decide) h53 largeBlock53 (by decide)
  have h55 := extend40 (e := cost55) 2048 (by decide) h54 largeBlock54 (by decide)
  have h56 := extend40 (e := cost56) 2048 (by decide) h55 largeBlock55 (by decide)
  have h57 := extend40 (e := cost57) 2048 (by decide) h56 largeBlock56 (by decide)
  have h58 := extend40 (e := cost58) 2048 (by decide) h57 largeBlock57 (by decide)
  have h59 := extend40 (e := cost59) 2048 (by decide) h58 largeBlock58 (by decide)
  have h60 := extend40 (e := cost60) 2048 (by decide) h59 largeBlock59 (by decide)
  have h61 := extend40 (e := cost61) 2048 (by decide) h60 largeBlock60 (by decide)
  have h62 := extend40 (e := cost62) 2048 (by decide) h61 largeBlock61 (by decide)
  have h63 := extend40 (e := cost63) 2048 (by decide) h62 largeBlock62 (by decide)
  have h64 := extend40 (e := cost64) 2048 (by decide) h63 largeBlock63 (by decide)
  have h65 := extend40 (e := cost65) 2048 (by decide) h64 largeBlock64 (by decide)
  have h66 := extend40 (e := cost66) 2048 (by decide) h65 largeBlock65 (by decide)
  have h67 := extend40 (e := cost67) 2048 (by decide) h66 largeBlock66 (by decide)
  have h68 := extend40 (e := cost68) 2048 (by decide) h67 largeBlock67 (by decide)
  have h69 := extend40 (e := cost69) 2048 (by decide) h68 largeBlock68 (by decide)
  have h70 := extend40 (e := cost70) 2048 (by decide) h69 largeBlock69 (by decide)
  have h71 := extend40 (e := cost71) 2048 (by decide) h70 largeBlock70 (by decide)
  have h72 := extend40 (e := cost72) 2048 (by decide) h71 largeBlock71 (by decide)
  have h73 := extend40 (e := cost73) 2048 (by decide) h72 largeBlock72 (by decide)
  have h74 := extend40 (e := cost74) 2048 (by decide) h73 largeBlock73 (by decide)
  have h75 := extend40 (e := cost75) 2048 (by decide) h74 largeBlock74 (by decide)
  have h76 := extend40 (e := cost76) 2048 (by decide) h75 largeBlock75 (by decide)
  have h77 := extend40 (e := cost77) 2048 (by decide) h76 largeBlock76 (by decide)
  have h78 := extend40 (e := cost78) 2048 (by decide) h77 largeBlock77 (by decide)
  have h79 := extend40 (e := cost79) 2048 (by decide) h78 largeBlock78 (by decide)
  have h80 := extend40 (e := cost80) 2048 (by decide) h79 largeBlock79 (by decide)
  have h81 := extend40 (e := cost81) 2048 (by decide) h80 largeBlock80 (by decide)
  have h82 := extend40 (e := cost82) 2048 (by decide) h81 largeBlock81 (by decide)
  have h83 := extend40 (e := cost83) 2048 (by decide) h82 largeBlock82 (by decide)
  have h84 := extend40 (e := cost84) 2048 (by decide) h83 largeBlock83 (by decide)
  have h85 := extend40 (e := cost85) 2048 (by decide) h84 largeBlock84 (by decide)
  have h86 := extend40 (e := cost86) 2048 (by decide) h85 largeBlock85 (by decide)
  have h87 := extend40 (e := cost87) 2048 (by decide) h86 largeBlock86 (by decide)
  have h88 := extend40 (e := cost88) 2048 (by decide) h87 largeBlock87 (by decide)
  have h89 := extend40 (e := cost89) 2048 (by decide) h88 largeBlock88 (by decide)
  have h90 := extend40 (e := cost90) 2048 (by decide) h89 largeBlock89 (by decide)
  have h91 := extend40 (e := cost91) 2048 (by decide) h90 largeBlock90 (by decide)
  have h92 := extend40 (e := cost92) 2048 (by decide) h91 largeBlock91 (by decide)
  have h93 := extend40 (e := cost93) 2048 (by decide) h92 largeBlock92 (by decide)
  have h94 := extend40 (e := cost94) 2048 (by decide) h93 largeBlock93 (by decide)
  have h95 := extend40 (e := cost95) 2048 (by decide) h94 largeBlock94 (by decide)
  have h96 := extend40 (e := cost96) 2048 (by decide) h95 largeBlock95 (by decide)
  have h97 := extend40 (e := cost97) 2048 (by decide) h96 largeBlock96 (by decide)
  have h98 := extend40 (e := cost98) 2048 (by decide) h97 largeBlock97 (by decide)
  have h99 := extend40 (e := cost99) 2048 (by decide) h98 largeBlock98 (by decide)
  have h100 := extend40 (e := cost100) 2048 (by decide) h99 largeBlock99 (by decide)
  have h101 := extend40 (e := cost101) 2048 (by decide) h100 largeBlock100 (by decide)
  have h102 := extend40 (e := cost102) 2048 (by decide) h101 largeBlock101 (by decide)
  have h103 := extend40 (e := cost103) 2048 (by decide) h102 largeBlock102 (by decide)
  have h104 := extend40 (e := cost104) 2048 (by decide) h103 largeBlock103 (by decide)
  have h105 := extend40 (e := cost105) 2048 (by decide) h104 largeBlock104 (by decide)
  have h106 := extend40 (e := cost106) 2048 (by decide) h105 largeBlock105 (by decide)
  have h107 := extend40 (e := cost107) 2048 (by decide) h106 largeBlock106 (by decide)
  have h108 := extend40 (e := cost108) 2048 (by decide) h107 largeBlock107 (by decide)
  have h109 := extend40 (e := cost109) 2048 (by decide) h108 largeBlock108 (by decide)
  have h110 := extend40 (e := cost110) 2048 (by decide) h109 largeBlock109 (by decide)
  have h111 := extend40 (e := cost111) 2048 (by decide) h110 largeBlock110 (by decide)
  have h112 := extend40 (e := cost112) 2048 (by decide) h111 largeBlock111 (by decide)
  have h113 := extend40 (e := cost113) 2048 (by decide) h112 largeBlock112 (by decide)
  have h114 := extend40 (e := cost114) 2048 (by decide) h113 largeBlock113 (by decide)
  have h115 := extend40 (e := cost115) 2048 (by decide) h114 largeBlock114 (by decide)
  have h116 := extend40 (e := cost116) 2048 (by decide) h115 largeBlock115 (by decide)
  have h117 := extend40 (e := cost117) 2048 (by decide) h116 largeBlock116 (by decide)
  have h118 := extend40 (e := cost118) 2048 (by decide) h117 largeBlock117 (by decide)
  have h119 := extend40 (e := cost119) 2048 (by decide) h118 largeBlock118 (by decide)
  have h120 := extend40 (e := cost120) 2048 (by decide) h119 largeBlock119 (by decide)
  have h121 := extend40 (e := cost121) 2048 (by decide) h120 largeBlock120 (by decide)
  have h122 := extend40 (e := cost122) 2048 (by decide) h121 largeBlock121 (by decide)
  have h123 := extend40 (e := cost123) 2048 (by decide) h122 largeBlock122 (by decide)
  have h124 := extend40 (e := cost124) 2048 (by decide) h123 largeBlock123 (by decide)
  have h125 := extend40 (e := cost125) 2048 (by decide) h124 largeBlock124 (by decide)
  have h126 := extend40 (e := cost126) 2048 (by decide) h125 largeBlock125 (by decide)
  have h127 := extend40 (e := cost127) 2048 (by decide) h126 largeBlock126 (by decide)
  have h128 := extend40 (e := cost128) 2048 (by decide) h127 largeBlock127 (by decide)
  exact h128

end NDCSGeneral.Q3.Forward
