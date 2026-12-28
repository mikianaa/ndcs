import NDCSGeneral.Q3.GridPart0
import NDCSGeneral.Q3.GridPart1
import NDCSGeneral.Q3.GridPart2
import NDCSGeneral.Q3.GridPart3
import NDCSGeneral.Q3.GridPart4
import NDCSGeneral.Q3.GridPart5
import NDCSGeneral.Q3.GridPart6
import NDCSGeneral.Q3.GridPart7
import NDCSGeneral.Q3.GridPart8
import NDCSGeneral.Q3.GridPart9
import NDCSGeneral.Q3.GridPart10
import NDCSGeneral.Q3.GridPart11
import NDCSGeneral.Q3.GridPart12
import NDCSGeneral.Q3.GridPart13
import NDCSGeneral.Q3.GridPart14
import NDCSGeneral.Q3.GridPart15

namespace NDCSGeneral.Q3.Grid
open DP Sieve Three

theorem extend {b : Nat} (n : Nat) {u v : Meter} (lim : 7+b+n ≤ 262144)
    (h : scan (strip 7 b) seed = u) (e : scan (segment (7+b) n) u = v) :
    scan (strip 7 (b+n)) seed = v := by
  have join (X Y : List Nat) (m : Meter) : scan (X++Y) m = scan Y (scan X m) := by
    induction X generalizing m with
    | nil => rfl
    | cons p X ih => exact ih (tick p m)
  rw [strip_add,strip_segment lim,join,h,e]

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
theorem grid_scan : scan (strip 7 262137) seed = meter128 := by
  have h0 : scan (strip 7 0) seed = meter0 := rfl
  have h1 := extend 2041 (by decide) h0 gridBlock0
  have h2 := extend 2048 (by decide) h1 gridBlock1
  have h3 := extend 2048 (by decide) h2 gridBlock2
  have h4 := extend 2048 (by decide) h3 gridBlock3
  have h5 := extend 2048 (by decide) h4 gridBlock4
  have h6 := extend 2048 (by decide) h5 gridBlock5
  have h7 := extend 2048 (by decide) h6 gridBlock6
  have h8 := extend 2048 (by decide) h7 gridBlock7
  have h9 := extend 2048 (by decide) h8 gridBlock8
  have h10 := extend 2048 (by decide) h9 gridBlock9
  have h11 := extend 2048 (by decide) h10 gridBlock10
  have h12 := extend 2048 (by decide) h11 gridBlock11
  have h13 := extend 2048 (by decide) h12 gridBlock12
  have h14 := extend 2048 (by decide) h13 gridBlock13
  have h15 := extend 2048 (by decide) h14 gridBlock14
  have h16 := extend 2048 (by decide) h15 gridBlock15
  have h17 := extend 2048 (by decide) h16 gridBlock16
  have h18 := extend 2048 (by decide) h17 gridBlock17
  have h19 := extend 2048 (by decide) h18 gridBlock18
  have h20 := extend 2048 (by decide) h19 gridBlock19
  have h21 := extend 2048 (by decide) h20 gridBlock20
  have h22 := extend 2048 (by decide) h21 gridBlock21
  have h23 := extend 2048 (by decide) h22 gridBlock22
  have h24 := extend 2048 (by decide) h23 gridBlock23
  have h25 := extend 2048 (by decide) h24 gridBlock24
  have h26 := extend 2048 (by decide) h25 gridBlock25
  have h27 := extend 2048 (by decide) h26 gridBlock26
  have h28 := extend 2048 (by decide) h27 gridBlock27
  have h29 := extend 2048 (by decide) h28 gridBlock28
  have h30 := extend 2048 (by decide) h29 gridBlock29
  have h31 := extend 2048 (by decide) h30 gridBlock30
  have h32 := extend 2048 (by decide) h31 gridBlock31
  have h33 := extend 2048 (by decide) h32 gridBlock32
  have h34 := extend 2048 (by decide) h33 gridBlock33
  have h35 := extend 2048 (by decide) h34 gridBlock34
  have h36 := extend 2048 (by decide) h35 gridBlock35
  have h37 := extend 2048 (by decide) h36 gridBlock36
  have h38 := extend 2048 (by decide) h37 gridBlock37
  have h39 := extend 2048 (by decide) h38 gridBlock38
  have h40 := extend 2048 (by decide) h39 gridBlock39
  have h41 := extend 2048 (by decide) h40 gridBlock40
  have h42 := extend 2048 (by decide) h41 gridBlock41
  have h43 := extend 2048 (by decide) h42 gridBlock42
  have h44 := extend 2048 (by decide) h43 gridBlock43
  have h45 := extend 2048 (by decide) h44 gridBlock44
  have h46 := extend 2048 (by decide) h45 gridBlock45
  have h47 := extend 2048 (by decide) h46 gridBlock46
  have h48 := extend 2048 (by decide) h47 gridBlock47
  have h49 := extend 2048 (by decide) h48 gridBlock48
  have h50 := extend 2048 (by decide) h49 gridBlock49
  have h51 := extend 2048 (by decide) h50 gridBlock50
  have h52 := extend 2048 (by decide) h51 gridBlock51
  have h53 := extend 2048 (by decide) h52 gridBlock52
  have h54 := extend 2048 (by decide) h53 gridBlock53
  have h55 := extend 2048 (by decide) h54 gridBlock54
  have h56 := extend 2048 (by decide) h55 gridBlock55
  have h57 := extend 2048 (by decide) h56 gridBlock56
  have h58 := extend 2048 (by decide) h57 gridBlock57
  have h59 := extend 2048 (by decide) h58 gridBlock58
  have h60 := extend 2048 (by decide) h59 gridBlock59
  have h61 := extend 2048 (by decide) h60 gridBlock60
  have h62 := extend 2048 (by decide) h61 gridBlock61
  have h63 := extend 2048 (by decide) h62 gridBlock62
  have h64 := extend 2048 (by decide) h63 gridBlock63
  have h65 := extend 2048 (by decide) h64 gridBlock64
  have h66 := extend 2048 (by decide) h65 gridBlock65
  have h67 := extend 2048 (by decide) h66 gridBlock66
  have h68 := extend 2048 (by decide) h67 gridBlock67
  have h69 := extend 2048 (by decide) h68 gridBlock68
  have h70 := extend 2048 (by decide) h69 gridBlock69
  have h71 := extend 2048 (by decide) h70 gridBlock70
  have h72 := extend 2048 (by decide) h71 gridBlock71
  have h73 := extend 2048 (by decide) h72 gridBlock72
  have h74 := extend 2048 (by decide) h73 gridBlock73
  have h75 := extend 2048 (by decide) h74 gridBlock74
  have h76 := extend 2048 (by decide) h75 gridBlock75
  have h77 := extend 2048 (by decide) h76 gridBlock76
  have h78 := extend 2048 (by decide) h77 gridBlock77
  have h79 := extend 2048 (by decide) h78 gridBlock78
  have h80 := extend 2048 (by decide) h79 gridBlock79
  have h81 := extend 2048 (by decide) h80 gridBlock80
  have h82 := extend 2048 (by decide) h81 gridBlock81
  have h83 := extend 2048 (by decide) h82 gridBlock82
  have h84 := extend 2048 (by decide) h83 gridBlock83
  have h85 := extend 2048 (by decide) h84 gridBlock84
  have h86 := extend 2048 (by decide) h85 gridBlock85
  have h87 := extend 2048 (by decide) h86 gridBlock86
  have h88 := extend 2048 (by decide) h87 gridBlock87
  have h89 := extend 2048 (by decide) h88 gridBlock88
  have h90 := extend 2048 (by decide) h89 gridBlock89
  have h91 := extend 2048 (by decide) h90 gridBlock90
  have h92 := extend 2048 (by decide) h91 gridBlock91
  have h93 := extend 2048 (by decide) h92 gridBlock92
  have h94 := extend 2048 (by decide) h93 gridBlock93
  have h95 := extend 2048 (by decide) h94 gridBlock94
  have h96 := extend 2048 (by decide) h95 gridBlock95
  have h97 := extend 2048 (by decide) h96 gridBlock96
  have h98 := extend 2048 (by decide) h97 gridBlock97
  have h99 := extend 2048 (by decide) h98 gridBlock98
  have h100 := extend 2048 (by decide) h99 gridBlock99
  have h101 := extend 2048 (by decide) h100 gridBlock100
  have h102 := extend 2048 (by decide) h101 gridBlock101
  have h103 := extend 2048 (by decide) h102 gridBlock102
  have h104 := extend 2048 (by decide) h103 gridBlock103
  have h105 := extend 2048 (by decide) h104 gridBlock104
  have h106 := extend 2048 (by decide) h105 gridBlock105
  have h107 := extend 2048 (by decide) h106 gridBlock106
  have h108 := extend 2048 (by decide) h107 gridBlock107
  have h109 := extend 2048 (by decide) h108 gridBlock108
  have h110 := extend 2048 (by decide) h109 gridBlock109
  have h111 := extend 2048 (by decide) h110 gridBlock110
  have h112 := extend 2048 (by decide) h111 gridBlock111
  have h113 := extend 2048 (by decide) h112 gridBlock112
  have h114 := extend 2048 (by decide) h113 gridBlock113
  have h115 := extend 2048 (by decide) h114 gridBlock114
  have h116 := extend 2048 (by decide) h115 gridBlock115
  have h117 := extend 2048 (by decide) h116 gridBlock116
  have h118 := extend 2048 (by decide) h117 gridBlock117
  have h119 := extend 2048 (by decide) h118 gridBlock118
  have h120 := extend 2048 (by decide) h119 gridBlock119
  have h121 := extend 2048 (by decide) h120 gridBlock120
  have h122 := extend 2048 (by decide) h121 gridBlock121
  have h123 := extend 2048 (by decide) h122 gridBlock122
  have h124 := extend 2048 (by decide) h123 gridBlock123
  have h125 := extend 2048 (by decide) h124 gridBlock124
  have h126 := extend 2048 (by decide) h125 gridBlock125
  have h127 := extend 2048 (by decide) h126 gridBlock126
  have h128 := extend 2048 (by decide) h127 gridBlock127
  exact h128

end NDCSGeneral.Q3.Grid
