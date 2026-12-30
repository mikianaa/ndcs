import NDCSGeneral.Q3.DoublePart0
import NDCSGeneral.Q3.DoublePart1
import NDCSGeneral.Q3.DoublePart2
import NDCSGeneral.Q3.DoublePart3
import NDCSGeneral.Q3.DoublePart4
import NDCSGeneral.Q3.DoublePart5
import NDCSGeneral.Q3.DoublePart6
import NDCSGeneral.Q3.DoublePart7
import NDCSGeneral.Q3.DoublePart8
import NDCSGeneral.Q3.DoublePart9
import NDCSGeneral.Q3.DoublePart10
import NDCSGeneral.Q3.DoublePart11
import NDCSGeneral.Q3.DoublePart12
import NDCSGeneral.Q3.DoublePart13
import NDCSGeneral.Q3.DoublePart14
import NDCSGeneral.Q3.DoublePart15

namespace NDCSGeneral.Q3.Double
open DP Sieve Three Twenty

theorem extend72 {b : Nat} (n : Nat) {a v : State} {c d e : Nat} (lim : 11+b+n ≤ 262144)
    (h : audit72 (strip 11 b) state0 = (c,a))
    (step : audit72 (segment (11+b) n) a = (d,v)) (eq : c+d=e) :
    audit72 (strip 11 (b+n)) state0 = (e,v) := by
  rw [strip_add,strip_segment lim]
  unfold audit72 at *
  rw [run_join,h]
  dsimp only
  rw [step,eq]

set_option maxRecDepth 12000
set_option maxHeartbeats 7200000
theorem double_run : audit72 route state0 = (cost128,state128) := by
  have h0 : audit72 (strip 11 0) state0 = (cost0,state0) := rfl
  have h1 := extend72 (e := cost1) 2037 (by decide) h0 doubleBlock0 (by decide)
  have h2 := extend72 (e := cost2) 2048 (by decide) h1 doubleBlock1 (by decide)
  have h3 := extend72 (e := cost3) 2048 (by decide) h2 doubleBlock2 (by decide)
  have h4 := extend72 (e := cost4) 2048 (by decide) h3 doubleBlock3 (by decide)
  have h5 := extend72 (e := cost5) 2048 (by decide) h4 doubleBlock4 (by decide)
  have h6 := extend72 (e := cost6) 2048 (by decide) h5 doubleBlock5 (by decide)
  have h7 := extend72 (e := cost7) 2048 (by decide) h6 doubleBlock6 (by decide)
  have h8 := extend72 (e := cost8) 2048 (by decide) h7 doubleBlock7 (by decide)
  have h9 := extend72 (e := cost9) 2048 (by decide) h8 doubleBlock8 (by decide)
  have h10 := extend72 (e := cost10) 2048 (by decide) h9 doubleBlock9 (by decide)
  have h11 := extend72 (e := cost11) 2048 (by decide) h10 doubleBlock10 (by decide)
  have h12 := extend72 (e := cost12) 2048 (by decide) h11 doubleBlock11 (by decide)
  have h13 := extend72 (e := cost13) 2048 (by decide) h12 doubleBlock12 (by decide)
  have h14 := extend72 (e := cost14) 2048 (by decide) h13 doubleBlock13 (by decide)
  have h15 := extend72 (e := cost15) 2048 (by decide) h14 doubleBlock14 (by decide)
  have h16 := extend72 (e := cost16) 2048 (by decide) h15 doubleBlock15 (by decide)
  have h17 := extend72 (e := cost17) 2048 (by decide) h16 doubleBlock16 (by decide)
  have h18 := extend72 (e := cost18) 2048 (by decide) h17 doubleBlock17 (by decide)
  have h19 := extend72 (e := cost19) 2048 (by decide) h18 doubleBlock18 (by decide)
  have h20 := extend72 (e := cost20) 2048 (by decide) h19 doubleBlock19 (by decide)
  have h21 := extend72 (e := cost21) 2048 (by decide) h20 doubleBlock20 (by decide)
  have h22 := extend72 (e := cost22) 2048 (by decide) h21 doubleBlock21 (by decide)
  have h23 := extend72 (e := cost23) 2048 (by decide) h22 doubleBlock22 (by decide)
  have h24 := extend72 (e := cost24) 2048 (by decide) h23 doubleBlock23 (by decide)
  have h25 := extend72 (e := cost25) 2048 (by decide) h24 doubleBlock24 (by decide)
  have h26 := extend72 (e := cost26) 2048 (by decide) h25 doubleBlock25 (by decide)
  have h27 := extend72 (e := cost27) 2048 (by decide) h26 doubleBlock26 (by decide)
  have h28 := extend72 (e := cost28) 2048 (by decide) h27 doubleBlock27 (by decide)
  have h29 := extend72 (e := cost29) 2048 (by decide) h28 doubleBlock28 (by decide)
  have h30 := extend72 (e := cost30) 2048 (by decide) h29 doubleBlock29 (by decide)
  have h31 := extend72 (e := cost31) 2048 (by decide) h30 doubleBlock30 (by decide)
  have h32 := extend72 (e := cost32) 2048 (by decide) h31 doubleBlock31 (by decide)
  have h33 := extend72 (e := cost33) 2048 (by decide) h32 doubleBlock32 (by decide)
  have h34 := extend72 (e := cost34) 2048 (by decide) h33 doubleBlock33 (by decide)
  have h35 := extend72 (e := cost35) 2048 (by decide) h34 doubleBlock34 (by decide)
  have h36 := extend72 (e := cost36) 2048 (by decide) h35 doubleBlock35 (by decide)
  have h37 := extend72 (e := cost37) 2048 (by decide) h36 doubleBlock36 (by decide)
  have h38 := extend72 (e := cost38) 2048 (by decide) h37 doubleBlock37 (by decide)
  have h39 := extend72 (e := cost39) 2048 (by decide) h38 doubleBlock38 (by decide)
  have h40 := extend72 (e := cost40) 2048 (by decide) h39 doubleBlock39 (by decide)
  have h41 := extend72 (e := cost41) 2048 (by decide) h40 doubleBlock40 (by decide)
  have h42 := extend72 (e := cost42) 2048 (by decide) h41 doubleBlock41 (by decide)
  have h43 := extend72 (e := cost43) 2048 (by decide) h42 doubleBlock42 (by decide)
  have h44 := extend72 (e := cost44) 2048 (by decide) h43 doubleBlock43 (by decide)
  have h45 := extend72 (e := cost45) 2048 (by decide) h44 doubleBlock44 (by decide)
  have h46 := extend72 (e := cost46) 2048 (by decide) h45 doubleBlock45 (by decide)
  have h47 := extend72 (e := cost47) 2048 (by decide) h46 doubleBlock46 (by decide)
  have h48 := extend72 (e := cost48) 2048 (by decide) h47 doubleBlock47 (by decide)
  have h49 := extend72 (e := cost49) 2048 (by decide) h48 doubleBlock48 (by decide)
  have h50 := extend72 (e := cost50) 2048 (by decide) h49 doubleBlock49 (by decide)
  have h51 := extend72 (e := cost51) 2048 (by decide) h50 doubleBlock50 (by decide)
  have h52 := extend72 (e := cost52) 2048 (by decide) h51 doubleBlock51 (by decide)
  have h53 := extend72 (e := cost53) 2048 (by decide) h52 doubleBlock52 (by decide)
  have h54 := extend72 (e := cost54) 2048 (by decide) h53 doubleBlock53 (by decide)
  have h55 := extend72 (e := cost55) 2048 (by decide) h54 doubleBlock54 (by decide)
  have h56 := extend72 (e := cost56) 2048 (by decide) h55 doubleBlock55 (by decide)
  have h57 := extend72 (e := cost57) 2048 (by decide) h56 doubleBlock56 (by decide)
  have h58 := extend72 (e := cost58) 2048 (by decide) h57 doubleBlock57 (by decide)
  have h59 := extend72 (e := cost59) 2048 (by decide) h58 doubleBlock58 (by decide)
  have h60 := extend72 (e := cost60) 2048 (by decide) h59 doubleBlock59 (by decide)
  have h61 := extend72 (e := cost61) 2048 (by decide) h60 doubleBlock60 (by decide)
  have h62 := extend72 (e := cost62) 2048 (by decide) h61 doubleBlock61 (by decide)
  have h63 := extend72 (e := cost63) 2048 (by decide) h62 doubleBlock62 (by decide)
  have h64 := extend72 (e := cost64) 2048 (by decide) h63 doubleBlock63 (by decide)
  have h65 := extend72 (e := cost65) 2048 (by decide) h64 doubleBlock64 (by decide)
  have h66 := extend72 (e := cost66) 2048 (by decide) h65 doubleBlock65 (by decide)
  have h67 := extend72 (e := cost67) 2048 (by decide) h66 doubleBlock66 (by decide)
  have h68 := extend72 (e := cost68) 2048 (by decide) h67 doubleBlock67 (by decide)
  have h69 := extend72 (e := cost69) 2048 (by decide) h68 doubleBlock68 (by decide)
  have h70 := extend72 (e := cost70) 2048 (by decide) h69 doubleBlock69 (by decide)
  have h71 := extend72 (e := cost71) 2048 (by decide) h70 doubleBlock70 (by decide)
  have h72 := extend72 (e := cost72) 2048 (by decide) h71 doubleBlock71 (by decide)
  have h73 := extend72 (e := cost73) 2048 (by decide) h72 doubleBlock72 (by decide)
  have h74 := extend72 (e := cost74) 2048 (by decide) h73 doubleBlock73 (by decide)
  have h75 := extend72 (e := cost75) 2048 (by decide) h74 doubleBlock74 (by decide)
  have h76 := extend72 (e := cost76) 2048 (by decide) h75 doubleBlock75 (by decide)
  have h77 := extend72 (e := cost77) 2048 (by decide) h76 doubleBlock76 (by decide)
  have h78 := extend72 (e := cost78) 2048 (by decide) h77 doubleBlock77 (by decide)
  have h79 := extend72 (e := cost79) 2048 (by decide) h78 doubleBlock78 (by decide)
  have h80 := extend72 (e := cost80) 2048 (by decide) h79 doubleBlock79 (by decide)
  have h81 := extend72 (e := cost81) 2048 (by decide) h80 doubleBlock80 (by decide)
  have h82 := extend72 (e := cost82) 2048 (by decide) h81 doubleBlock81 (by decide)
  have h83 := extend72 (e := cost83) 2048 (by decide) h82 doubleBlock82 (by decide)
  have h84 := extend72 (e := cost84) 2048 (by decide) h83 doubleBlock83 (by decide)
  have h85 := extend72 (e := cost85) 2048 (by decide) h84 doubleBlock84 (by decide)
  have h86 := extend72 (e := cost86) 2048 (by decide) h85 doubleBlock85 (by decide)
  have h87 := extend72 (e := cost87) 2048 (by decide) h86 doubleBlock86 (by decide)
  have h88 := extend72 (e := cost88) 2048 (by decide) h87 doubleBlock87 (by decide)
  have h89 := extend72 (e := cost89) 2048 (by decide) h88 doubleBlock88 (by decide)
  have h90 := extend72 (e := cost90) 2048 (by decide) h89 doubleBlock89 (by decide)
  have h91 := extend72 (e := cost91) 2048 (by decide) h90 doubleBlock90 (by decide)
  have h92 := extend72 (e := cost92) 2048 (by decide) h91 doubleBlock91 (by decide)
  have h93 := extend72 (e := cost93) 2048 (by decide) h92 doubleBlock92 (by decide)
  have h94 := extend72 (e := cost94) 2048 (by decide) h93 doubleBlock93 (by decide)
  have h95 := extend72 (e := cost95) 2048 (by decide) h94 doubleBlock94 (by decide)
  have h96 := extend72 (e := cost96) 2048 (by decide) h95 doubleBlock95 (by decide)
  have h97 := extend72 (e := cost97) 2048 (by decide) h96 doubleBlock96 (by decide)
  have h98 := extend72 (e := cost98) 2048 (by decide) h97 doubleBlock97 (by decide)
  have h99 := extend72 (e := cost99) 2048 (by decide) h98 doubleBlock98 (by decide)
  have h100 := extend72 (e := cost100) 2048 (by decide) h99 doubleBlock99 (by decide)
  have h101 := extend72 (e := cost101) 2048 (by decide) h100 doubleBlock100 (by decide)
  have h102 := extend72 (e := cost102) 2048 (by decide) h101 doubleBlock101 (by decide)
  have h103 := extend72 (e := cost103) 2048 (by decide) h102 doubleBlock102 (by decide)
  have h104 := extend72 (e := cost104) 2048 (by decide) h103 doubleBlock103 (by decide)
  have h105 := extend72 (e := cost105) 2048 (by decide) h104 doubleBlock104 (by decide)
  have h106 := extend72 (e := cost106) 2048 (by decide) h105 doubleBlock105 (by decide)
  have h107 := extend72 (e := cost107) 2048 (by decide) h106 doubleBlock106 (by decide)
  have h108 := extend72 (e := cost108) 2048 (by decide) h107 doubleBlock107 (by decide)
  have h109 := extend72 (e := cost109) 2048 (by decide) h108 doubleBlock108 (by decide)
  have h110 := extend72 (e := cost110) 2048 (by decide) h109 doubleBlock109 (by decide)
  have h111 := extend72 (e := cost111) 2048 (by decide) h110 doubleBlock110 (by decide)
  have h112 := extend72 (e := cost112) 2048 (by decide) h111 doubleBlock111 (by decide)
  have h113 := extend72 (e := cost113) 2048 (by decide) h112 doubleBlock112 (by decide)
  have h114 := extend72 (e := cost114) 2048 (by decide) h113 doubleBlock113 (by decide)
  have h115 := extend72 (e := cost115) 2048 (by decide) h114 doubleBlock114 (by decide)
  have h116 := extend72 (e := cost116) 2048 (by decide) h115 doubleBlock115 (by decide)
  have h117 := extend72 (e := cost117) 2048 (by decide) h116 doubleBlock116 (by decide)
  have h118 := extend72 (e := cost118) 2048 (by decide) h117 doubleBlock117 (by decide)
  have h119 := extend72 (e := cost119) 2048 (by decide) h118 doubleBlock118 (by decide)
  have h120 := extend72 (e := cost120) 2048 (by decide) h119 doubleBlock119 (by decide)
  have h121 := extend72 (e := cost121) 2048 (by decide) h120 doubleBlock120 (by decide)
  have h122 := extend72 (e := cost122) 2048 (by decide) h121 doubleBlock121 (by decide)
  have h123 := extend72 (e := cost123) 2048 (by decide) h122 doubleBlock122 (by decide)
  have h124 := extend72 (e := cost124) 2048 (by decide) h123 doubleBlock123 (by decide)
  have h125 := extend72 (e := cost125) 2048 (by decide) h124 doubleBlock124 (by decide)
  have h126 := extend72 (e := cost126) 2048 (by decide) h125 doubleBlock125 (by decide)
  have h127 := extend72 (e := cost127) 2048 (by decide) h126 doubleBlock126 (by decide)
  have h128 := extend72 (e := cost128) 2048 (by decide) h127 doubleBlock127 (by decide)
  exact h128

end NDCSGeneral.Q3.Double
