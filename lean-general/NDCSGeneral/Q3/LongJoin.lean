import NDCSGeneral.Q3.LongPart0
import NDCSGeneral.Q3.LongPart1
import NDCSGeneral.Q3.LongPart2
import NDCSGeneral.Q3.LongPart3
import NDCSGeneral.Q3.LongPart4
import NDCSGeneral.Q3.LongPart5
import NDCSGeneral.Q3.LongPart6
import NDCSGeneral.Q3.LongPart7
import NDCSGeneral.Q3.LongPart8
import NDCSGeneral.Q3.LongPart9
import NDCSGeneral.Q3.LongPart10
import NDCSGeneral.Q3.LongPart11
import NDCSGeneral.Q3.LongPart12
import NDCSGeneral.Q3.LongPart13
import NDCSGeneral.Q3.LongPart14
import NDCSGeneral.Q3.LongPart15

namespace NDCSGeneral.Q3.Wide
open DP Sieve Three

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
theorem long_scan : scan (strip 11 262133) seed = meter128 := by
  have h0 : scan (strip 11 0) seed = meter0 := rfl
  have h1 := extend 2037 (by decide) h0 longBlock0
  have h2 := extend 2048 (by decide) h1 longBlock1
  have h3 := extend 2048 (by decide) h2 longBlock2
  have h4 := extend 2048 (by decide) h3 longBlock3
  have h5 := extend 2048 (by decide) h4 longBlock4
  have h6 := extend 2048 (by decide) h5 longBlock5
  have h7 := extend 2048 (by decide) h6 longBlock6
  have h8 := extend 2048 (by decide) h7 longBlock7
  have h9 := extend 2048 (by decide) h8 longBlock8
  have h10 := extend 2048 (by decide) h9 longBlock9
  have h11 := extend 2048 (by decide) h10 longBlock10
  have h12 := extend 2048 (by decide) h11 longBlock11
  have h13 := extend 2048 (by decide) h12 longBlock12
  have h14 := extend 2048 (by decide) h13 longBlock13
  have h15 := extend 2048 (by decide) h14 longBlock14
  have h16 := extend 2048 (by decide) h15 longBlock15
  have h17 := extend 2048 (by decide) h16 longBlock16
  have h18 := extend 2048 (by decide) h17 longBlock17
  have h19 := extend 2048 (by decide) h18 longBlock18
  have h20 := extend 2048 (by decide) h19 longBlock19
  have h21 := extend 2048 (by decide) h20 longBlock20
  have h22 := extend 2048 (by decide) h21 longBlock21
  have h23 := extend 2048 (by decide) h22 longBlock22
  have h24 := extend 2048 (by decide) h23 longBlock23
  have h25 := extend 2048 (by decide) h24 longBlock24
  have h26 := extend 2048 (by decide) h25 longBlock25
  have h27 := extend 2048 (by decide) h26 longBlock26
  have h28 := extend 2048 (by decide) h27 longBlock27
  have h29 := extend 2048 (by decide) h28 longBlock28
  have h30 := extend 2048 (by decide) h29 longBlock29
  have h31 := extend 2048 (by decide) h30 longBlock30
  have h32 := extend 2048 (by decide) h31 longBlock31
  have h33 := extend 2048 (by decide) h32 longBlock32
  have h34 := extend 2048 (by decide) h33 longBlock33
  have h35 := extend 2048 (by decide) h34 longBlock34
  have h36 := extend 2048 (by decide) h35 longBlock35
  have h37 := extend 2048 (by decide) h36 longBlock36
  have h38 := extend 2048 (by decide) h37 longBlock37
  have h39 := extend 2048 (by decide) h38 longBlock38
  have h40 := extend 2048 (by decide) h39 longBlock39
  have h41 := extend 2048 (by decide) h40 longBlock40
  have h42 := extend 2048 (by decide) h41 longBlock41
  have h43 := extend 2048 (by decide) h42 longBlock42
  have h44 := extend 2048 (by decide) h43 longBlock43
  have h45 := extend 2048 (by decide) h44 longBlock44
  have h46 := extend 2048 (by decide) h45 longBlock45
  have h47 := extend 2048 (by decide) h46 longBlock46
  have h48 := extend 2048 (by decide) h47 longBlock47
  have h49 := extend 2048 (by decide) h48 longBlock48
  have h50 := extend 2048 (by decide) h49 longBlock49
  have h51 := extend 2048 (by decide) h50 longBlock50
  have h52 := extend 2048 (by decide) h51 longBlock51
  have h53 := extend 2048 (by decide) h52 longBlock52
  have h54 := extend 2048 (by decide) h53 longBlock53
  have h55 := extend 2048 (by decide) h54 longBlock54
  have h56 := extend 2048 (by decide) h55 longBlock55
  have h57 := extend 2048 (by decide) h56 longBlock56
  have h58 := extend 2048 (by decide) h57 longBlock57
  have h59 := extend 2048 (by decide) h58 longBlock58
  have h60 := extend 2048 (by decide) h59 longBlock59
  have h61 := extend 2048 (by decide) h60 longBlock60
  have h62 := extend 2048 (by decide) h61 longBlock61
  have h63 := extend 2048 (by decide) h62 longBlock62
  have h64 := extend 2048 (by decide) h63 longBlock63
  have h65 := extend 2048 (by decide) h64 longBlock64
  have h66 := extend 2048 (by decide) h65 longBlock65
  have h67 := extend 2048 (by decide) h66 longBlock66
  have h68 := extend 2048 (by decide) h67 longBlock67
  have h69 := extend 2048 (by decide) h68 longBlock68
  have h70 := extend 2048 (by decide) h69 longBlock69
  have h71 := extend 2048 (by decide) h70 longBlock70
  have h72 := extend 2048 (by decide) h71 longBlock71
  have h73 := extend 2048 (by decide) h72 longBlock72
  have h74 := extend 2048 (by decide) h73 longBlock73
  have h75 := extend 2048 (by decide) h74 longBlock74
  have h76 := extend 2048 (by decide) h75 longBlock75
  have h77 := extend 2048 (by decide) h76 longBlock76
  have h78 := extend 2048 (by decide) h77 longBlock77
  have h79 := extend 2048 (by decide) h78 longBlock78
  have h80 := extend 2048 (by decide) h79 longBlock79
  have h81 := extend 2048 (by decide) h80 longBlock80
  have h82 := extend 2048 (by decide) h81 longBlock81
  have h83 := extend 2048 (by decide) h82 longBlock82
  have h84 := extend 2048 (by decide) h83 longBlock83
  have h85 := extend 2048 (by decide) h84 longBlock84
  have h86 := extend 2048 (by decide) h85 longBlock85
  have h87 := extend 2048 (by decide) h86 longBlock86
  have h88 := extend 2048 (by decide) h87 longBlock87
  have h89 := extend 2048 (by decide) h88 longBlock88
  have h90 := extend 2048 (by decide) h89 longBlock89
  have h91 := extend 2048 (by decide) h90 longBlock90
  have h92 := extend 2048 (by decide) h91 longBlock91
  have h93 := extend 2048 (by decide) h92 longBlock92
  have h94 := extend 2048 (by decide) h93 longBlock93
  have h95 := extend 2048 (by decide) h94 longBlock94
  have h96 := extend 2048 (by decide) h95 longBlock95
  have h97 := extend 2048 (by decide) h96 longBlock96
  have h98 := extend 2048 (by decide) h97 longBlock97
  have h99 := extend 2048 (by decide) h98 longBlock98
  have h100 := extend 2048 (by decide) h99 longBlock99
  have h101 := extend 2048 (by decide) h100 longBlock100
  have h102 := extend 2048 (by decide) h101 longBlock101
  have h103 := extend 2048 (by decide) h102 longBlock102
  have h104 := extend 2048 (by decide) h103 longBlock103
  have h105 := extend 2048 (by decide) h104 longBlock104
  have h106 := extend 2048 (by decide) h105 longBlock105
  have h107 := extend 2048 (by decide) h106 longBlock106
  have h108 := extend 2048 (by decide) h107 longBlock107
  have h109 := extend 2048 (by decide) h108 longBlock108
  have h110 := extend 2048 (by decide) h109 longBlock109
  have h111 := extend 2048 (by decide) h110 longBlock110
  have h112 := extend 2048 (by decide) h111 longBlock111
  have h113 := extend 2048 (by decide) h112 longBlock112
  have h114 := extend 2048 (by decide) h113 longBlock113
  have h115 := extend 2048 (by decide) h114 longBlock114
  have h116 := extend 2048 (by decide) h115 longBlock115
  have h117 := extend 2048 (by decide) h116 longBlock116
  have h118 := extend 2048 (by decide) h117 longBlock117
  have h119 := extend 2048 (by decide) h118 longBlock118
  have h120 := extend 2048 (by decide) h119 longBlock119
  have h121 := extend 2048 (by decide) h120 longBlock120
  have h122 := extend 2048 (by decide) h121 longBlock121
  have h123 := extend 2048 (by decide) h122 longBlock122
  have h124 := extend 2048 (by decide) h123 longBlock123
  have h125 := extend 2048 (by decide) h124 longBlock124
  have h126 := extend 2048 (by decide) h125 longBlock125
  have h127 := extend 2048 (by decide) h126 longBlock126
  have h128 := extend 2048 (by decide) h127 longBlock127
  exact h128

end NDCSGeneral.Q3.Wide
