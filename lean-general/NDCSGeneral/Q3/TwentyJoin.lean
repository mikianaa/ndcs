import NDCSGeneral.Q3.TwentyPart0
import NDCSGeneral.Q3.TwentyPart1
import NDCSGeneral.Q3.TwentyPart2
import NDCSGeneral.Q3.TwentyPart3
import NDCSGeneral.Q3.TwentyPart4
import NDCSGeneral.Q3.TwentyPart5
import NDCSGeneral.Q3.TwentyPart6
import NDCSGeneral.Q3.TwentyPart7
import NDCSGeneral.Q3.TwentyPart8
import NDCSGeneral.Q3.TwentyPart9
import NDCSGeneral.Q3.TwentyPart10
import NDCSGeneral.Q3.TwentyPart11
import NDCSGeneral.Q3.TwentyPart12
import NDCSGeneral.Q3.TwentyPart13
import NDCSGeneral.Q3.TwentyPart14
import NDCSGeneral.Q3.TwentyPart15

namespace NDCSGeneral.Q3.Twenty
open DP Sieve Three Grid

theorem extend {b : Nat} (n : Nat) {u v : Meter} (lim : 11+b+n ≤ 262144)
    (h : scan (strip 11 b) seed = u) (e : scan (segment (11+b) n) u = v) :
    scan (strip 11 (b+n)) seed = v := by
  have join (X Y : List Nat) (m : Meter) : scan (X++Y) m = scan Y (scan X m) := by
    induction X generalizing m with
    | nil => rfl
    | cons p X ih => exact ih (tick p m)
  rw [strip_add,strip_segment lim,join,h,e]

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
theorem twenty_scan : scan (strip 11 262133) seed = meter128 := by
  have h0 : scan (strip 11 0) seed = meter0 := rfl
  have h1 := extend 2037 (by decide) h0 knotBlock0
  have h2 := extend 2048 (by decide) h1 knotBlock1
  have h3 := extend 2048 (by decide) h2 knotBlock2
  have h4 := extend 2048 (by decide) h3 knotBlock3
  have h5 := extend 2048 (by decide) h4 knotBlock4
  have h6 := extend 2048 (by decide) h5 knotBlock5
  have h7 := extend 2048 (by decide) h6 knotBlock6
  have h8 := extend 2048 (by decide) h7 knotBlock7
  have h9 := extend 2048 (by decide) h8 knotBlock8
  have h10 := extend 2048 (by decide) h9 knotBlock9
  have h11 := extend 2048 (by decide) h10 knotBlock10
  have h12 := extend 2048 (by decide) h11 knotBlock11
  have h13 := extend 2048 (by decide) h12 knotBlock12
  have h14 := extend 2048 (by decide) h13 knotBlock13
  have h15 := extend 2048 (by decide) h14 knotBlock14
  have h16 := extend 2048 (by decide) h15 knotBlock15
  have h17 := extend 2048 (by decide) h16 knotBlock16
  have h18 := extend 2048 (by decide) h17 knotBlock17
  have h19 := extend 2048 (by decide) h18 knotBlock18
  have h20 := extend 2048 (by decide) h19 knotBlock19
  have h21 := extend 2048 (by decide) h20 knotBlock20
  have h22 := extend 2048 (by decide) h21 knotBlock21
  have h23 := extend 2048 (by decide) h22 knotBlock22
  have h24 := extend 2048 (by decide) h23 knotBlock23
  have h25 := extend 2048 (by decide) h24 knotBlock24
  have h26 := extend 2048 (by decide) h25 knotBlock25
  have h27 := extend 2048 (by decide) h26 knotBlock26
  have h28 := extend 2048 (by decide) h27 knotBlock27
  have h29 := extend 2048 (by decide) h28 knotBlock28
  have h30 := extend 2048 (by decide) h29 knotBlock29
  have h31 := extend 2048 (by decide) h30 knotBlock30
  have h32 := extend 2048 (by decide) h31 knotBlock31
  have h33 := extend 2048 (by decide) h32 knotBlock32
  have h34 := extend 2048 (by decide) h33 knotBlock33
  have h35 := extend 2048 (by decide) h34 knotBlock34
  have h36 := extend 2048 (by decide) h35 knotBlock35
  have h37 := extend 2048 (by decide) h36 knotBlock36
  have h38 := extend 2048 (by decide) h37 knotBlock37
  have h39 := extend 2048 (by decide) h38 knotBlock38
  have h40 := extend 2048 (by decide) h39 knotBlock39
  have h41 := extend 2048 (by decide) h40 knotBlock40
  have h42 := extend 2048 (by decide) h41 knotBlock41
  have h43 := extend 2048 (by decide) h42 knotBlock42
  have h44 := extend 2048 (by decide) h43 knotBlock43
  have h45 := extend 2048 (by decide) h44 knotBlock44
  have h46 := extend 2048 (by decide) h45 knotBlock45
  have h47 := extend 2048 (by decide) h46 knotBlock46
  have h48 := extend 2048 (by decide) h47 knotBlock47
  have h49 := extend 2048 (by decide) h48 knotBlock48
  have h50 := extend 2048 (by decide) h49 knotBlock49
  have h51 := extend 2048 (by decide) h50 knotBlock50
  have h52 := extend 2048 (by decide) h51 knotBlock51
  have h53 := extend 2048 (by decide) h52 knotBlock52
  have h54 := extend 2048 (by decide) h53 knotBlock53
  have h55 := extend 2048 (by decide) h54 knotBlock54
  have h56 := extend 2048 (by decide) h55 knotBlock55
  have h57 := extend 2048 (by decide) h56 knotBlock56
  have h58 := extend 2048 (by decide) h57 knotBlock57
  have h59 := extend 2048 (by decide) h58 knotBlock58
  have h60 := extend 2048 (by decide) h59 knotBlock59
  have h61 := extend 2048 (by decide) h60 knotBlock60
  have h62 := extend 2048 (by decide) h61 knotBlock61
  have h63 := extend 2048 (by decide) h62 knotBlock62
  have h64 := extend 2048 (by decide) h63 knotBlock63
  have h65 := extend 2048 (by decide) h64 knotBlock64
  have h66 := extend 2048 (by decide) h65 knotBlock65
  have h67 := extend 2048 (by decide) h66 knotBlock66
  have h68 := extend 2048 (by decide) h67 knotBlock67
  have h69 := extend 2048 (by decide) h68 knotBlock68
  have h70 := extend 2048 (by decide) h69 knotBlock69
  have h71 := extend 2048 (by decide) h70 knotBlock70
  have h72 := extend 2048 (by decide) h71 knotBlock71
  have h73 := extend 2048 (by decide) h72 knotBlock72
  have h74 := extend 2048 (by decide) h73 knotBlock73
  have h75 := extend 2048 (by decide) h74 knotBlock74
  have h76 := extend 2048 (by decide) h75 knotBlock75
  have h77 := extend 2048 (by decide) h76 knotBlock76
  have h78 := extend 2048 (by decide) h77 knotBlock77
  have h79 := extend 2048 (by decide) h78 knotBlock78
  have h80 := extend 2048 (by decide) h79 knotBlock79
  have h81 := extend 2048 (by decide) h80 knotBlock80
  have h82 := extend 2048 (by decide) h81 knotBlock81
  have h83 := extend 2048 (by decide) h82 knotBlock82
  have h84 := extend 2048 (by decide) h83 knotBlock83
  have h85 := extend 2048 (by decide) h84 knotBlock84
  have h86 := extend 2048 (by decide) h85 knotBlock85
  have h87 := extend 2048 (by decide) h86 knotBlock86
  have h88 := extend 2048 (by decide) h87 knotBlock87
  have h89 := extend 2048 (by decide) h88 knotBlock88
  have h90 := extend 2048 (by decide) h89 knotBlock89
  have h91 := extend 2048 (by decide) h90 knotBlock90
  have h92 := extend 2048 (by decide) h91 knotBlock91
  have h93 := extend 2048 (by decide) h92 knotBlock92
  have h94 := extend 2048 (by decide) h93 knotBlock93
  have h95 := extend 2048 (by decide) h94 knotBlock94
  have h96 := extend 2048 (by decide) h95 knotBlock95
  have h97 := extend 2048 (by decide) h96 knotBlock96
  have h98 := extend 2048 (by decide) h97 knotBlock97
  have h99 := extend 2048 (by decide) h98 knotBlock98
  have h100 := extend 2048 (by decide) h99 knotBlock99
  have h101 := extend 2048 (by decide) h100 knotBlock100
  have h102 := extend 2048 (by decide) h101 knotBlock101
  have h103 := extend 2048 (by decide) h102 knotBlock102
  have h104 := extend 2048 (by decide) h103 knotBlock103
  have h105 := extend 2048 (by decide) h104 knotBlock104
  have h106 := extend 2048 (by decide) h105 knotBlock105
  have h107 := extend 2048 (by decide) h106 knotBlock106
  have h108 := extend 2048 (by decide) h107 knotBlock107
  have h109 := extend 2048 (by decide) h108 knotBlock108
  have h110 := extend 2048 (by decide) h109 knotBlock109
  have h111 := extend 2048 (by decide) h110 knotBlock110
  have h112 := extend 2048 (by decide) h111 knotBlock111
  have h113 := extend 2048 (by decide) h112 knotBlock112
  have h114 := extend 2048 (by decide) h113 knotBlock113
  have h115 := extend 2048 (by decide) h114 knotBlock114
  have h116 := extend 2048 (by decide) h115 knotBlock115
  have h117 := extend 2048 (by decide) h116 knotBlock116
  have h118 := extend 2048 (by decide) h117 knotBlock117
  have h119 := extend 2048 (by decide) h118 knotBlock118
  have h120 := extend 2048 (by decide) h119 knotBlock119
  have h121 := extend 2048 (by decide) h120 knotBlock120
  have h122 := extend 2048 (by decide) h121 knotBlock121
  have h123 := extend 2048 (by decide) h122 knotBlock122
  have h124 := extend 2048 (by decide) h123 knotBlock123
  have h125 := extend 2048 (by decide) h124 knotBlock124
  have h126 := extend 2048 (by decide) h125 knotBlock125
  have h127 := extend 2048 (by decide) h126 knotBlock126
  have h128 := extend 2048 (by decide) h127 knotBlock127
  exact h128

end NDCSGeneral.Q3.Twenty
