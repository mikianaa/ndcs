import NDCSGeneral.Q3.CellPart0
import NDCSGeneral.Q3.CellPart1
import NDCSGeneral.Q3.CellPart2
import NDCSGeneral.Q3.CellPart3
import NDCSGeneral.Q3.CellPart4
import NDCSGeneral.Q3.CellPart5
import NDCSGeneral.Q3.CellPart6
import NDCSGeneral.Q3.CellPart7
import NDCSGeneral.Q3.CellPart8
import NDCSGeneral.Q3.CellPart9
import NDCSGeneral.Q3.CellPart10
import NDCSGeneral.Q3.CellPart11
import NDCSGeneral.Q3.CellPart12
import NDCSGeneral.Q3.CellPart13
import NDCSGeneral.Q3.CellPart14
import NDCSGeneral.Q3.CellPart15
import NDCSGeneral.Q3.CellCases

namespace NDCSGeneral.Q3.Cells
open DP Sieve Three

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

theorem cells_done : To 262139 cell128 cost6 cost5 := by
  have h0 := cell_initial
  have h1 := cell_more 2043 (by decide) h0 cellBlock0
  have h2 := cell_more 2048 (by decide) h1 cellBlock1
  have h3 := cell_more 2048 (by decide) h2 cellBlock2
  have h4 := cell_more 2048 (by decide) h3 cellBlock3
  have h5 := cell_more 2048 (by decide) h4 cellBlock4
  have h6 := cell_more 2048 (by decide) h5 cellBlock5
  have h7 := cell_more 2048 (by decide) h6 cellBlock6
  have h8 := cell_more 2048 (by decide) h7 cellBlock7
  have h9 := cell_more 2048 (by decide) h8 cellBlock8
  have h10 := cell_more 2048 (by decide) h9 cellBlock9
  have h11 := cell_more 2048 (by decide) h10 cellBlock10
  have h12 := cell_more 2048 (by decide) h11 cellBlock11
  have h13 := cell_more 2048 (by decide) h12 cellBlock12
  have h14 := cell_more 2048 (by decide) h13 cellBlock13
  have h15 := cell_more 2048 (by decide) h14 cellBlock14
  have h16 := cell_more 2048 (by decide) h15 cellBlock15
  have h17 := cell_more 2048 (by decide) h16 cellBlock16
  have h18 := cell_more 2048 (by decide) h17 cellBlock17
  have h19 := cell_more 2048 (by decide) h18 cellBlock18
  have h20 := cell_more 2048 (by decide) h19 cellBlock19
  have h21 := cell_more 2048 (by decide) h20 cellBlock20
  have h22 := cell_more 2048 (by decide) h21 cellBlock21
  have h23 := cell_more 2048 (by decide) h22 cellBlock22
  have h24 := cell_more 2048 (by decide) h23 cellBlock23
  have h25 := cell_more 2048 (by decide) h24 cellBlock24
  have h26 := cell_more 2048 (by decide) h25 cellBlock25
  have h27 := cell_more 2048 (by decide) h26 cellBlock26
  have h28 := cell_more 2048 (by decide) h27 cellBlock27
  have h29 := cell_more 2048 (by decide) h28 cellBlock28
  have h30 := cell_more 2048 (by decide) h29 cellBlock29
  have h31 := cell_more 2048 (by decide) h30 cellBlock30
  have h32 := cell_more 2048 (by decide) h31 cellBlock31
  have h33 := cell_more 2048 (by decide) h32 cellBlock32
  have h34 := cell_more 2048 (by decide) h33 cellBlock33
  have h35 := cell_more 2048 (by decide) h34 cellBlock34
  have h36 := cell_more 2048 (by decide) h35 cellBlock35
  have h37 := cell_more 2048 (by decide) h36 cellBlock36
  have h38 := cell_more 2048 (by decide) h37 cellBlock37
  have h39 := cell_more 2048 (by decide) h38 cellBlock38
  have h40 := cell_more 2048 (by decide) h39 cellBlock39
  have h41 := cell_more 2048 (by decide) h40 cellBlock40
  have h42 := cell_more 2048 (by decide) h41 cellBlock41
  have h43 := cell_more 2048 (by decide) h42 cellBlock42
  have h44 := cell_more 2048 (by decide) h43 cellBlock43
  have h45 := cell_more 2048 (by decide) h44 cellBlock44
  have h46 := cell_more 2048 (by decide) h45 cellBlock45
  have h47 := cell_more 2048 (by decide) h46 cellBlock46
  have h48 := cell_more 2048 (by decide) h47 cellBlock47
  have h49 := cell_more 2048 (by decide) h48 cellBlock48
  have h50 := cell_more 2048 (by decide) h49 cellBlock49
  have h51 := cell_more 2048 (by decide) h50 cellBlock50
  have h52 := cell_more 2048 (by decide) h51 cellBlock51
  have h53 := cell_more 2048 (by decide) h52 cellBlock52
  have h54 := cell_more 2048 (by decide) h53 cellBlock53
  have h55 := cell_more 2048 (by decide) h54 cellBlock54
  have h56 := cell_more 2048 (by decide) h55 cellBlock55
  have h57 := cell_more 2048 (by decide) h56 cellBlock56
  have h58 := cell_more 2048 (by decide) h57 cellBlock57
  have h59 := cell_more 2048 (by decide) h58 cellBlock58
  have h60 := cell_more 2048 (by decide) h59 cellBlock59
  have h61 := cell_more 2048 (by decide) h60 cellBlock60
  have h62 := cell_more 2048 (by decide) h61 cellBlock61
  have h63 := cell_more 2048 (by decide) h62 cellBlock62
  have h64 := cell_more 2048 (by decide) h63 cellBlock63
  have h65 := cell_more 2048 (by decide) h64 cellBlock64
  have h66 := cell_more 2048 (by decide) h65 cellBlock65
  have h67 := cell_more 2048 (by decide) h66 cellBlock66
  have h68 := cell_more 2048 (by decide) h67 cellBlock67
  have h69 := cell_more 2048 (by decide) h68 cellBlock68
  have h70 := cell_more 2048 (by decide) h69 cellBlock69
  have h71 := cell_more 2048 (by decide) h70 cellBlock70
  have h72 := cell_more 2048 (by decide) h71 cellBlock71
  have h73 := cell_more 2048 (by decide) h72 cellBlock72
  have h74 := cell_more 2048 (by decide) h73 cellBlock73
  have h75 := cell_more 2048 (by decide) h74 cellBlock74
  have h76 := cell_more 2048 (by decide) h75 cellBlock75
  have h77 := cell_more 2048 (by decide) h76 cellBlock76
  have h78 := cell_more 2048 (by decide) h77 cellBlock77
  have h79 := cell_more 2048 (by decide) h78 cellBlock78
  have h80 := cell_more 2048 (by decide) h79 cellBlock79
  have h81 := cell_more 2048 (by decide) h80 cellBlock80
  have h82 := cell_more 2048 (by decide) h81 cellBlock81
  have h83 := cell_more 2048 (by decide) h82 cellBlock82
  have h84 := cell_more 2048 (by decide) h83 cellBlock83
  have h85 := cell_more 2048 (by decide) h84 cellBlock84
  have h86 := cell_more 2048 (by decide) h85 cellBlock85
  have h87 := cell_more 2048 (by decide) h86 cellBlock86
  have h88 := cell_more 2048 (by decide) h87 cellBlock87
  have h89 := cell_more 2048 (by decide) h88 cellBlock88
  have h90 := cell_more 2048 (by decide) h89 cellBlock89
  have h91 := cell_more 2048 (by decide) h90 cellBlock90
  have h92 := cell_more 2048 (by decide) h91 cellBlock91
  have h93 := cell_more 2048 (by decide) h92 cellBlock92
  have h94 := cell_more 2048 (by decide) h93 cellBlock93
  have h95 := cell_more 2048 (by decide) h94 cellBlock94
  have h96 := cell_more 2048 (by decide) h95 cellBlock95
  have h97 := cell_more 2048 (by decide) h96 cellBlock96
  have h98 := cell_more 2048 (by decide) h97 cellBlock97
  have h99 := cell_more 2048 (by decide) h98 cellBlock98
  have h100 := cell_more 2048 (by decide) h99 cellBlock99
  have h101 := cell_more 2048 (by decide) h100 cellBlock100
  have h102 := cell_more 2048 (by decide) h101 cellBlock101
  have h103 := cell_more 2048 (by decide) h102 cellBlock102
  have h104 := cell_more 2048 (by decide) h103 cellBlock103
  have h105 := cell_more 2048 (by decide) h104 cellBlock104
  have h106 := cell_more 2048 (by decide) h105 cellBlock105
  have h107 := cell_more 2048 (by decide) h106 cellBlock106
  have h108 := cell_more 2048 (by decide) h107 cellBlock107
  have h109 := cell_more 2048 (by decide) h108 cellBlock108
  have h110 := cell_more 2048 (by decide) h109 cellBlock109
  have h111 := cell_more 2048 (by decide) h110 cellBlock110
  have h112 := cell_more 2048 (by decide) h111 cellBlock111
  have h113 := cell_more 2048 (by decide) h112 cellBlock112
  have h114 := cell_more 2048 (by decide) h113 cellBlock113
  have h115 := cell_more 2048 (by decide) h114 cellBlock114
  have h116 := cell_more 2048 (by decide) h115 cellBlock115
  have h117 := cell_more 2048 (by decide) h116 cellBlock116
  have h118 := cell_more 2048 (by decide) h117 cellBlock117
  have h119 := cell_more 2048 (by decide) h118 cellBlock118
  have h120 := cell_more 2048 (by decide) h119 cellBlock119
  have h121 := cell_more 2048 (by decide) h120 cellBlock120
  have h122 := cell_more 2048 (by decide) h121 cellBlock121
  have h123 := cell_more 2048 (by decide) h122 cellBlock122
  have h124 := cell_more 2048 (by decide) h123 cellBlock123
  have h125 := cell_more 2048 (by decide) h124 cellBlock124
  have h126 := cell_more 2048 (by decide) h125 cellBlock125
  have h127 := cell_more 2048 (by decide) h126 cellBlock126
  have h128 := cell_more 2048 (by decide) h127 cellBlock127
  exact h128

end NDCSGeneral.Q3.Cells
