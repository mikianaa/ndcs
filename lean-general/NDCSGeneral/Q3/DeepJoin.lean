import NDCSGeneral.Q3.DeepPart0
import NDCSGeneral.Q3.DeepPart1
import NDCSGeneral.Q3.DeepPart2
import NDCSGeneral.Q3.DeepPart3
import NDCSGeneral.Q3.DeepPart4
import NDCSGeneral.Q3.DeepPart5
import NDCSGeneral.Q3.DeepPart6
import NDCSGeneral.Q3.DeepPart7
import NDCSGeneral.Q3.DeepPart8
import NDCSGeneral.Q3.DeepPart9
import NDCSGeneral.Q3.DeepPart10
import NDCSGeneral.Q3.DeepPart11
import NDCSGeneral.Q3.DeepPart12
import NDCSGeneral.Q3.DeepPart13
import NDCSGeneral.Q3.DeepPart14
import NDCSGeneral.Q3.DeepPart15

namespace NDCSGeneral.Q3.Blocked
open DP Sieve Three Grid

theorem extend {b : Nat} (n : Nat) {u v : Bank} (lim : 23+b+n ≤ 262144)
    (h : scan (strip 23 b) seed = u) (e : scan (segment (23+b) n) u = v) :
    scan (strip 23 (b+n)) seed = v := by
  have join (X Y : List Nat) (m : Bank) : scan (X++Y) m = scan Y (scan X m) := by
    induction X generalizing m with
    | nil => rfl
    | cons p X ih => exact ih (tick p m)
  rw [strip_add,strip_segment lim,join,h,e]

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
theorem deep_scan : scan (strip 23 262121) seed = meter128 := by
  have h0 : scan (strip 23 0) seed = meter0 := rfl
  have h1 := extend 2025 (by decide) h0 deepBlock0
  have h2 := extend 2048 (by decide) h1 deepBlock1
  have h3 := extend 2048 (by decide) h2 deepBlock2
  have h4 := extend 2048 (by decide) h3 deepBlock3
  have h5 := extend 2048 (by decide) h4 deepBlock4
  have h6 := extend 2048 (by decide) h5 deepBlock5
  have h7 := extend 2048 (by decide) h6 deepBlock6
  have h8 := extend 2048 (by decide) h7 deepBlock7
  have h9 := extend 2048 (by decide) h8 deepBlock8
  have h10 := extend 2048 (by decide) h9 deepBlock9
  have h11 := extend 2048 (by decide) h10 deepBlock10
  have h12 := extend 2048 (by decide) h11 deepBlock11
  have h13 := extend 2048 (by decide) h12 deepBlock12
  have h14 := extend 2048 (by decide) h13 deepBlock13
  have h15 := extend 2048 (by decide) h14 deepBlock14
  have h16 := extend 2048 (by decide) h15 deepBlock15
  have h17 := extend 2048 (by decide) h16 deepBlock16
  have h18 := extend 2048 (by decide) h17 deepBlock17
  have h19 := extend 2048 (by decide) h18 deepBlock18
  have h20 := extend 2048 (by decide) h19 deepBlock19
  have h21 := extend 2048 (by decide) h20 deepBlock20
  have h22 := extend 2048 (by decide) h21 deepBlock21
  have h23 := extend 2048 (by decide) h22 deepBlock22
  have h24 := extend 2048 (by decide) h23 deepBlock23
  have h25 := extend 2048 (by decide) h24 deepBlock24
  have h26 := extend 2048 (by decide) h25 deepBlock25
  have h27 := extend 2048 (by decide) h26 deepBlock26
  have h28 := extend 2048 (by decide) h27 deepBlock27
  have h29 := extend 2048 (by decide) h28 deepBlock28
  have h30 := extend 2048 (by decide) h29 deepBlock29
  have h31 := extend 2048 (by decide) h30 deepBlock30
  have h32 := extend 2048 (by decide) h31 deepBlock31
  have h33 := extend 2048 (by decide) h32 deepBlock32
  have h34 := extend 2048 (by decide) h33 deepBlock33
  have h35 := extend 2048 (by decide) h34 deepBlock34
  have h36 := extend 2048 (by decide) h35 deepBlock35
  have h37 := extend 2048 (by decide) h36 deepBlock36
  have h38 := extend 2048 (by decide) h37 deepBlock37
  have h39 := extend 2048 (by decide) h38 deepBlock38
  have h40 := extend 2048 (by decide) h39 deepBlock39
  have h41 := extend 2048 (by decide) h40 deepBlock40
  have h42 := extend 2048 (by decide) h41 deepBlock41
  have h43 := extend 2048 (by decide) h42 deepBlock42
  have h44 := extend 2048 (by decide) h43 deepBlock43
  have h45 := extend 2048 (by decide) h44 deepBlock44
  have h46 := extend 2048 (by decide) h45 deepBlock45
  have h47 := extend 2048 (by decide) h46 deepBlock46
  have h48 := extend 2048 (by decide) h47 deepBlock47
  have h49 := extend 2048 (by decide) h48 deepBlock48
  have h50 := extend 2048 (by decide) h49 deepBlock49
  have h51 := extend 2048 (by decide) h50 deepBlock50
  have h52 := extend 2048 (by decide) h51 deepBlock51
  have h53 := extend 2048 (by decide) h52 deepBlock52
  have h54 := extend 2048 (by decide) h53 deepBlock53
  have h55 := extend 2048 (by decide) h54 deepBlock54
  have h56 := extend 2048 (by decide) h55 deepBlock55
  have h57 := extend 2048 (by decide) h56 deepBlock56
  have h58 := extend 2048 (by decide) h57 deepBlock57
  have h59 := extend 2048 (by decide) h58 deepBlock58
  have h60 := extend 2048 (by decide) h59 deepBlock59
  have h61 := extend 2048 (by decide) h60 deepBlock60
  have h62 := extend 2048 (by decide) h61 deepBlock61
  have h63 := extend 2048 (by decide) h62 deepBlock62
  have h64 := extend 2048 (by decide) h63 deepBlock63
  have h65 := extend 2048 (by decide) h64 deepBlock64
  have h66 := extend 2048 (by decide) h65 deepBlock65
  have h67 := extend 2048 (by decide) h66 deepBlock66
  have h68 := extend 2048 (by decide) h67 deepBlock67
  have h69 := extend 2048 (by decide) h68 deepBlock68
  have h70 := extend 2048 (by decide) h69 deepBlock69
  have h71 := extend 2048 (by decide) h70 deepBlock70
  have h72 := extend 2048 (by decide) h71 deepBlock71
  have h73 := extend 2048 (by decide) h72 deepBlock72
  have h74 := extend 2048 (by decide) h73 deepBlock73
  have h75 := extend 2048 (by decide) h74 deepBlock74
  have h76 := extend 2048 (by decide) h75 deepBlock75
  have h77 := extend 2048 (by decide) h76 deepBlock76
  have h78 := extend 2048 (by decide) h77 deepBlock77
  have h79 := extend 2048 (by decide) h78 deepBlock78
  have h80 := extend 2048 (by decide) h79 deepBlock79
  have h81 := extend 2048 (by decide) h80 deepBlock80
  have h82 := extend 2048 (by decide) h81 deepBlock81
  have h83 := extend 2048 (by decide) h82 deepBlock82
  have h84 := extend 2048 (by decide) h83 deepBlock83
  have h85 := extend 2048 (by decide) h84 deepBlock84
  have h86 := extend 2048 (by decide) h85 deepBlock85
  have h87 := extend 2048 (by decide) h86 deepBlock86
  have h88 := extend 2048 (by decide) h87 deepBlock87
  have h89 := extend 2048 (by decide) h88 deepBlock88
  have h90 := extend 2048 (by decide) h89 deepBlock89
  have h91 := extend 2048 (by decide) h90 deepBlock90
  have h92 := extend 2048 (by decide) h91 deepBlock91
  have h93 := extend 2048 (by decide) h92 deepBlock92
  have h94 := extend 2048 (by decide) h93 deepBlock93
  have h95 := extend 2048 (by decide) h94 deepBlock94
  have h96 := extend 2048 (by decide) h95 deepBlock95
  have h97 := extend 2048 (by decide) h96 deepBlock96
  have h98 := extend 2048 (by decide) h97 deepBlock97
  have h99 := extend 2048 (by decide) h98 deepBlock98
  have h100 := extend 2048 (by decide) h99 deepBlock99
  have h101 := extend 2048 (by decide) h100 deepBlock100
  have h102 := extend 2048 (by decide) h101 deepBlock101
  have h103 := extend 2048 (by decide) h102 deepBlock102
  have h104 := extend 2048 (by decide) h103 deepBlock103
  have h105 := extend 2048 (by decide) h104 deepBlock104
  have h106 := extend 2048 (by decide) h105 deepBlock105
  have h107 := extend 2048 (by decide) h106 deepBlock106
  have h108 := extend 2048 (by decide) h107 deepBlock107
  have h109 := extend 2048 (by decide) h108 deepBlock108
  have h110 := extend 2048 (by decide) h109 deepBlock109
  have h111 := extend 2048 (by decide) h110 deepBlock110
  have h112 := extend 2048 (by decide) h111 deepBlock111
  have h113 := extend 2048 (by decide) h112 deepBlock112
  have h114 := extend 2048 (by decide) h113 deepBlock113
  have h115 := extend 2048 (by decide) h114 deepBlock114
  have h116 := extend 2048 (by decide) h115 deepBlock115
  have h117 := extend 2048 (by decide) h116 deepBlock116
  have h118 := extend 2048 (by decide) h117 deepBlock117
  have h119 := extend 2048 (by decide) h118 deepBlock118
  have h120 := extend 2048 (by decide) h119 deepBlock119
  have h121 := extend 2048 (by decide) h120 deepBlock120
  have h122 := extend 2048 (by decide) h121 deepBlock121
  have h123 := extend 2048 (by decide) h122 deepBlock122
  have h124 := extend 2048 (by decide) h123 deepBlock123
  have h125 := extend 2048 (by decide) h124 deepBlock124
  have h126 := extend 2048 (by decide) h125 deepBlock125
  have h127 := extend 2048 (by decide) h126 deepBlock126
  have h128 := extend 2048 (by decide) h127 deepBlock127
  exact h128

end NDCSGeneral.Q3.Blocked
