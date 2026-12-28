import NDCSGeneral.Q3.AfterPart0
import NDCSGeneral.Q3.AfterPart1
import NDCSGeneral.Q3.AfterPart2
import NDCSGeneral.Q3.AfterPart3
import NDCSGeneral.Q3.AfterPart4
import NDCSGeneral.Q3.AfterPart5
import NDCSGeneral.Q3.AfterPart6
import NDCSGeneral.Q3.AfterPart7
import NDCSGeneral.Q3.AfterPart8
import NDCSGeneral.Q3.AfterPart9
import NDCSGeneral.Q3.AfterPart10
import NDCSGeneral.Q3.AfterPart11
import NDCSGeneral.Q3.AfterPart12
import NDCSGeneral.Q3.AfterPart13
import NDCSGeneral.Q3.AfterPart14
import NDCSGeneral.Q3.AfterPart15

namespace NDCSGeneral.Q3.After
open DP Sieve Three Grid

theorem extend {b : Nat} (n : Nat) {u v : Meter} (lim : 13+b+n ≤ 262144)
    (h : scan (strip 13 b) seed = u) (e : scan (segment (13+b) n) u = v) :
    scan (strip 13 (b+n)) seed = v := by
  have join (X Y : List Nat) (m : Meter) : scan (X++Y) m = scan Y (scan X m) := by
    induction X generalizing m with
    | nil => rfl
    | cons p X ih => exact ih (tick p m)
  rw [strip_add,strip_segment lim,join,h,e]

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
theorem after_scan : scan (strip 13 262131) seed = meter128 := by
  have h0 : scan (strip 13 0) seed = meter0 := rfl
  have h1 := extend 2035 (by decide) h0 lateBlock0
  have h2 := extend 2048 (by decide) h1 lateBlock1
  have h3 := extend 2048 (by decide) h2 lateBlock2
  have h4 := extend 2048 (by decide) h3 lateBlock3
  have h5 := extend 2048 (by decide) h4 lateBlock4
  have h6 := extend 2048 (by decide) h5 lateBlock5
  have h7 := extend 2048 (by decide) h6 lateBlock6
  have h8 := extend 2048 (by decide) h7 lateBlock7
  have h9 := extend 2048 (by decide) h8 lateBlock8
  have h10 := extend 2048 (by decide) h9 lateBlock9
  have h11 := extend 2048 (by decide) h10 lateBlock10
  have h12 := extend 2048 (by decide) h11 lateBlock11
  have h13 := extend 2048 (by decide) h12 lateBlock12
  have h14 := extend 2048 (by decide) h13 lateBlock13
  have h15 := extend 2048 (by decide) h14 lateBlock14
  have h16 := extend 2048 (by decide) h15 lateBlock15
  have h17 := extend 2048 (by decide) h16 lateBlock16
  have h18 := extend 2048 (by decide) h17 lateBlock17
  have h19 := extend 2048 (by decide) h18 lateBlock18
  have h20 := extend 2048 (by decide) h19 lateBlock19
  have h21 := extend 2048 (by decide) h20 lateBlock20
  have h22 := extend 2048 (by decide) h21 lateBlock21
  have h23 := extend 2048 (by decide) h22 lateBlock22
  have h24 := extend 2048 (by decide) h23 lateBlock23
  have h25 := extend 2048 (by decide) h24 lateBlock24
  have h26 := extend 2048 (by decide) h25 lateBlock25
  have h27 := extend 2048 (by decide) h26 lateBlock26
  have h28 := extend 2048 (by decide) h27 lateBlock27
  have h29 := extend 2048 (by decide) h28 lateBlock28
  have h30 := extend 2048 (by decide) h29 lateBlock29
  have h31 := extend 2048 (by decide) h30 lateBlock30
  have h32 := extend 2048 (by decide) h31 lateBlock31
  have h33 := extend 2048 (by decide) h32 lateBlock32
  have h34 := extend 2048 (by decide) h33 lateBlock33
  have h35 := extend 2048 (by decide) h34 lateBlock34
  have h36 := extend 2048 (by decide) h35 lateBlock35
  have h37 := extend 2048 (by decide) h36 lateBlock36
  have h38 := extend 2048 (by decide) h37 lateBlock37
  have h39 := extend 2048 (by decide) h38 lateBlock38
  have h40 := extend 2048 (by decide) h39 lateBlock39
  have h41 := extend 2048 (by decide) h40 lateBlock40
  have h42 := extend 2048 (by decide) h41 lateBlock41
  have h43 := extend 2048 (by decide) h42 lateBlock42
  have h44 := extend 2048 (by decide) h43 lateBlock43
  have h45 := extend 2048 (by decide) h44 lateBlock44
  have h46 := extend 2048 (by decide) h45 lateBlock45
  have h47 := extend 2048 (by decide) h46 lateBlock46
  have h48 := extend 2048 (by decide) h47 lateBlock47
  have h49 := extend 2048 (by decide) h48 lateBlock48
  have h50 := extend 2048 (by decide) h49 lateBlock49
  have h51 := extend 2048 (by decide) h50 lateBlock50
  have h52 := extend 2048 (by decide) h51 lateBlock51
  have h53 := extend 2048 (by decide) h52 lateBlock52
  have h54 := extend 2048 (by decide) h53 lateBlock53
  have h55 := extend 2048 (by decide) h54 lateBlock54
  have h56 := extend 2048 (by decide) h55 lateBlock55
  have h57 := extend 2048 (by decide) h56 lateBlock56
  have h58 := extend 2048 (by decide) h57 lateBlock57
  have h59 := extend 2048 (by decide) h58 lateBlock58
  have h60 := extend 2048 (by decide) h59 lateBlock59
  have h61 := extend 2048 (by decide) h60 lateBlock60
  have h62 := extend 2048 (by decide) h61 lateBlock61
  have h63 := extend 2048 (by decide) h62 lateBlock62
  have h64 := extend 2048 (by decide) h63 lateBlock63
  have h65 := extend 2048 (by decide) h64 lateBlock64
  have h66 := extend 2048 (by decide) h65 lateBlock65
  have h67 := extend 2048 (by decide) h66 lateBlock66
  have h68 := extend 2048 (by decide) h67 lateBlock67
  have h69 := extend 2048 (by decide) h68 lateBlock68
  have h70 := extend 2048 (by decide) h69 lateBlock69
  have h71 := extend 2048 (by decide) h70 lateBlock70
  have h72 := extend 2048 (by decide) h71 lateBlock71
  have h73 := extend 2048 (by decide) h72 lateBlock72
  have h74 := extend 2048 (by decide) h73 lateBlock73
  have h75 := extend 2048 (by decide) h74 lateBlock74
  have h76 := extend 2048 (by decide) h75 lateBlock75
  have h77 := extend 2048 (by decide) h76 lateBlock76
  have h78 := extend 2048 (by decide) h77 lateBlock77
  have h79 := extend 2048 (by decide) h78 lateBlock78
  have h80 := extend 2048 (by decide) h79 lateBlock79
  have h81 := extend 2048 (by decide) h80 lateBlock80
  have h82 := extend 2048 (by decide) h81 lateBlock81
  have h83 := extend 2048 (by decide) h82 lateBlock82
  have h84 := extend 2048 (by decide) h83 lateBlock83
  have h85 := extend 2048 (by decide) h84 lateBlock84
  have h86 := extend 2048 (by decide) h85 lateBlock85
  have h87 := extend 2048 (by decide) h86 lateBlock86
  have h88 := extend 2048 (by decide) h87 lateBlock87
  have h89 := extend 2048 (by decide) h88 lateBlock88
  have h90 := extend 2048 (by decide) h89 lateBlock89
  have h91 := extend 2048 (by decide) h90 lateBlock90
  have h92 := extend 2048 (by decide) h91 lateBlock91
  have h93 := extend 2048 (by decide) h92 lateBlock92
  have h94 := extend 2048 (by decide) h93 lateBlock93
  have h95 := extend 2048 (by decide) h94 lateBlock94
  have h96 := extend 2048 (by decide) h95 lateBlock95
  have h97 := extend 2048 (by decide) h96 lateBlock96
  have h98 := extend 2048 (by decide) h97 lateBlock97
  have h99 := extend 2048 (by decide) h98 lateBlock98
  have h100 := extend 2048 (by decide) h99 lateBlock99
  have h101 := extend 2048 (by decide) h100 lateBlock100
  have h102 := extend 2048 (by decide) h101 lateBlock101
  have h103 := extend 2048 (by decide) h102 lateBlock102
  have h104 := extend 2048 (by decide) h103 lateBlock103
  have h105 := extend 2048 (by decide) h104 lateBlock104
  have h106 := extend 2048 (by decide) h105 lateBlock105
  have h107 := extend 2048 (by decide) h106 lateBlock106
  have h108 := extend 2048 (by decide) h107 lateBlock107
  have h109 := extend 2048 (by decide) h108 lateBlock108
  have h110 := extend 2048 (by decide) h109 lateBlock109
  have h111 := extend 2048 (by decide) h110 lateBlock110
  have h112 := extend 2048 (by decide) h111 lateBlock111
  have h113 := extend 2048 (by decide) h112 lateBlock112
  have h114 := extend 2048 (by decide) h113 lateBlock113
  have h115 := extend 2048 (by decide) h114 lateBlock114
  have h116 := extend 2048 (by decide) h115 lateBlock115
  have h117 := extend 2048 (by decide) h116 lateBlock116
  have h118 := extend 2048 (by decide) h117 lateBlock117
  have h119 := extend 2048 (by decide) h118 lateBlock118
  have h120 := extend 2048 (by decide) h119 lateBlock119
  have h121 := extend 2048 (by decide) h120 lateBlock120
  have h122 := extend 2048 (by decide) h121 lateBlock121
  have h123 := extend 2048 (by decide) h122 lateBlock122
  have h124 := extend 2048 (by decide) h123 lateBlock123
  have h125 := extend 2048 (by decide) h124 lateBlock124
  have h126 := extend 2048 (by decide) h125 lateBlock125
  have h127 := extend 2048 (by decide) h126 lateBlock126
  have h128 := extend 2048 (by decide) h127 lateBlock127
  exact h128

end NDCSGeneral.Q3.After
