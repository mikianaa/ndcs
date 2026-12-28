import NDCSGeneral.Q3.TwinPart0
import NDCSGeneral.Q3.TwinPart1
import NDCSGeneral.Q3.TwinPart2
import NDCSGeneral.Q3.TwinPart3
import NDCSGeneral.Q3.TwinPart4
import NDCSGeneral.Q3.TwinPart5
import NDCSGeneral.Q3.TwinPart6
import NDCSGeneral.Q3.TwinPart7
import NDCSGeneral.Q3.TwinPart8
import NDCSGeneral.Q3.TwinPart9
import NDCSGeneral.Q3.TwinPart10
import NDCSGeneral.Q3.TwinPart11
import NDCSGeneral.Q3.TwinPart12
import NDCSGeneral.Q3.TwinPart13
import NDCSGeneral.Q3.TwinPart14
import NDCSGeneral.Q3.TwinPart15
import NDCSGeneral.Q3.TwinJoin
import NDCSGeneral.Q3.DiscountProof

namespace NDCSGeneral.Q3.Three
open DP

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

theorem twin_result : Accum 262137 twinState128 price36 price45 := by
  have h0 := twin_initial
  have h1 := twin_more 2041 (by decide) h0 twinBlock0
  have h2 := twin_more 2048 (by decide) h1 twinBlock1
  have h3 := twin_more 2048 (by decide) h2 twinBlock2
  have h4 := twin_more 2048 (by decide) h3 twinBlock3
  have h5 := twin_more 2048 (by decide) h4 twinBlock4
  have h6 := twin_more 2048 (by decide) h5 twinBlock5
  have h7 := twin_more 2048 (by decide) h6 twinBlock6
  have h8 := twin_more 2048 (by decide) h7 twinBlock7
  have h9 := twin_more 2048 (by decide) h8 twinBlock8
  have h10 := twin_more 2048 (by decide) h9 twinBlock9
  have h11 := twin_more 2048 (by decide) h10 twinBlock10
  have h12 := twin_more 2048 (by decide) h11 twinBlock11
  have h13 := twin_more 2048 (by decide) h12 twinBlock12
  have h14 := twin_more 2048 (by decide) h13 twinBlock13
  have h15 := twin_more 2048 (by decide) h14 twinBlock14
  have h16 := twin_more 2048 (by decide) h15 twinBlock15
  have h17 := twin_more 2048 (by decide) h16 twinBlock16
  have h18 := twin_more 2048 (by decide) h17 twinBlock17
  have h19 := twin_more 2048 (by decide) h18 twinBlock18
  have h20 := twin_more 2048 (by decide) h19 twinBlock19
  have h21 := twin_more 2048 (by decide) h20 twinBlock20
  have h22 := twin_more 2048 (by decide) h21 twinBlock21
  have h23 := twin_more 2048 (by decide) h22 twinBlock22
  have h24 := twin_more 2048 (by decide) h23 twinBlock23
  have h25 := twin_more 2048 (by decide) h24 twinBlock24
  have h26 := twin_more 2048 (by decide) h25 twinBlock25
  have h27 := twin_more 2048 (by decide) h26 twinBlock26
  have h28 := twin_more 2048 (by decide) h27 twinBlock27
  have h29 := twin_more 2048 (by decide) h28 twinBlock28
  have h30 := twin_more 2048 (by decide) h29 twinBlock29
  have h31 := twin_more 2048 (by decide) h30 twinBlock30
  have h32 := twin_more 2048 (by decide) h31 twinBlock31
  have h33 := twin_more 2048 (by decide) h32 twinBlock32
  have h34 := twin_more 2048 (by decide) h33 twinBlock33
  have h35 := twin_more 2048 (by decide) h34 twinBlock34
  have h36 := twin_more 2048 (by decide) h35 twinBlock35
  have h37 := twin_more 2048 (by decide) h36 twinBlock36
  have h38 := twin_more 2048 (by decide) h37 twinBlock37
  have h39 := twin_more 2048 (by decide) h38 twinBlock38
  have h40 := twin_more 2048 (by decide) h39 twinBlock39
  have h41 := twin_more 2048 (by decide) h40 twinBlock40
  have h42 := twin_more 2048 (by decide) h41 twinBlock41
  have h43 := twin_more 2048 (by decide) h42 twinBlock42
  have h44 := twin_more 2048 (by decide) h43 twinBlock43
  have h45 := twin_more 2048 (by decide) h44 twinBlock44
  have h46 := twin_more 2048 (by decide) h45 twinBlock45
  have h47 := twin_more 2048 (by decide) h46 twinBlock46
  have h48 := twin_more 2048 (by decide) h47 twinBlock47
  have h49 := twin_more 2048 (by decide) h48 twinBlock48
  have h50 := twin_more 2048 (by decide) h49 twinBlock49
  have h51 := twin_more 2048 (by decide) h50 twinBlock50
  have h52 := twin_more 2048 (by decide) h51 twinBlock51
  have h53 := twin_more 2048 (by decide) h52 twinBlock52
  have h54 := twin_more 2048 (by decide) h53 twinBlock53
  have h55 := twin_more 2048 (by decide) h54 twinBlock54
  have h56 := twin_more 2048 (by decide) h55 twinBlock55
  have h57 := twin_more 2048 (by decide) h56 twinBlock56
  have h58 := twin_more 2048 (by decide) h57 twinBlock57
  have h59 := twin_more 2048 (by decide) h58 twinBlock58
  have h60 := twin_more 2048 (by decide) h59 twinBlock59
  have h61 := twin_more 2048 (by decide) h60 twinBlock60
  have h62 := twin_more 2048 (by decide) h61 twinBlock61
  have h63 := twin_more 2048 (by decide) h62 twinBlock62
  have h64 := twin_more 2048 (by decide) h63 twinBlock63
  have h65 := twin_more 2048 (by decide) h64 twinBlock64
  have h66 := twin_more 2048 (by decide) h65 twinBlock65
  have h67 := twin_more 2048 (by decide) h66 twinBlock66
  have h68 := twin_more 2048 (by decide) h67 twinBlock67
  have h69 := twin_more 2048 (by decide) h68 twinBlock68
  have h70 := twin_more 2048 (by decide) h69 twinBlock69
  have h71 := twin_more 2048 (by decide) h70 twinBlock70
  have h72 := twin_more 2048 (by decide) h71 twinBlock71
  have h73 := twin_more 2048 (by decide) h72 twinBlock72
  have h74 := twin_more 2048 (by decide) h73 twinBlock73
  have h75 := twin_more 2048 (by decide) h74 twinBlock74
  have h76 := twin_more 2048 (by decide) h75 twinBlock75
  have h77 := twin_more 2048 (by decide) h76 twinBlock76
  have h78 := twin_more 2048 (by decide) h77 twinBlock77
  have h79 := twin_more 2048 (by decide) h78 twinBlock78
  have h80 := twin_more 2048 (by decide) h79 twinBlock79
  have h81 := twin_more 2048 (by decide) h80 twinBlock80
  have h82 := twin_more 2048 (by decide) h81 twinBlock81
  have h83 := twin_more 2048 (by decide) h82 twinBlock82
  have h84 := twin_more 2048 (by decide) h83 twinBlock83
  have h85 := twin_more 2048 (by decide) h84 twinBlock84
  have h86 := twin_more 2048 (by decide) h85 twinBlock85
  have h87 := twin_more 2048 (by decide) h86 twinBlock86
  have h88 := twin_more 2048 (by decide) h87 twinBlock87
  have h89 := twin_more 2048 (by decide) h88 twinBlock88
  have h90 := twin_more 2048 (by decide) h89 twinBlock89
  have h91 := twin_more 2048 (by decide) h90 twinBlock90
  have h92 := twin_more 2048 (by decide) h91 twinBlock91
  have h93 := twin_more 2048 (by decide) h92 twinBlock92
  have h94 := twin_more 2048 (by decide) h93 twinBlock93
  have h95 := twin_more 2048 (by decide) h94 twinBlock94
  have h96 := twin_more 2048 (by decide) h95 twinBlock95
  have h97 := twin_more 2048 (by decide) h96 twinBlock96
  have h98 := twin_more 2048 (by decide) h97 twinBlock97
  have h99 := twin_more 2048 (by decide) h98 twinBlock98
  have h100 := twin_more 2048 (by decide) h99 twinBlock99
  have h101 := twin_more 2048 (by decide) h100 twinBlock100
  have h102 := twin_more 2048 (by decide) h101 twinBlock101
  have h103 := twin_more 2048 (by decide) h102 twinBlock102
  have h104 := twin_more 2048 (by decide) h103 twinBlock103
  have h105 := twin_more 2048 (by decide) h104 twinBlock104
  have h106 := twin_more 2048 (by decide) h105 twinBlock105
  have h107 := twin_more 2048 (by decide) h106 twinBlock106
  have h108 := twin_more 2048 (by decide) h107 twinBlock107
  have h109 := twin_more 2048 (by decide) h108 twinBlock108
  have h110 := twin_more 2048 (by decide) h109 twinBlock109
  have h111 := twin_more 2048 (by decide) h110 twinBlock110
  have h112 := twin_more 2048 (by decide) h111 twinBlock111
  have h113 := twin_more 2048 (by decide) h112 twinBlock112
  have h114 := twin_more 2048 (by decide) h113 twinBlock113
  have h115 := twin_more 2048 (by decide) h114 twinBlock114
  have h116 := twin_more 2048 (by decide) h115 twinBlock115
  have h117 := twin_more 2048 (by decide) h116 twinBlock116
  have h118 := twin_more 2048 (by decide) h117 twinBlock117
  have h119 := twin_more 2048 (by decide) h118 twinBlock118
  have h120 := twin_more 2048 (by decide) h119 twinBlock119
  have h121 := twin_more 2048 (by decide) h120 twinBlock120
  have h122 := twin_more 2048 (by decide) h121 twinBlock121
  have h123 := twin_more 2048 (by decide) h122 twinBlock122
  have h124 := twin_more 2048 (by decide) h123 twinBlock123
  have h125 := twin_more 2048 (by decide) h124 twinBlock124
  have h126 := twin_more 2048 (by decide) h125 twinBlock125
  have h127 := twin_more 2048 (by decide) h126 twinBlock126
  have h128 := twin_more 2048 (by decide) h127 twinBlock127

  exact h128

theorem run36 : FiveRun 3 6 38 62 price36 :=
  ⟨twinState128,twin_result.1,by decide +kernel⟩

theorem run45 : FiveRun 4 5 46 54 price45 :=
  ⟨twinState128,twin_result.2,by decide +kernel⟩

theorem triple_repeat : TripleRepeat := of_five_calculations run36 run45 discount36

end NDCSGeneral.Q3.Three
