import NDCSGeneral.Q3.ExtraPart0
import NDCSGeneral.Q3.ExtraPart1
import NDCSGeneral.Q3.ExtraPart2
import NDCSGeneral.Q3.ExtraPart3
import NDCSGeneral.Q3.ExtraPart4
import NDCSGeneral.Q3.ExtraPart5
import NDCSGeneral.Q3.ExtraPart6
import NDCSGeneral.Q3.ExtraPart7
import NDCSGeneral.Q3.ExtraPart8
import NDCSGeneral.Q3.ExtraPart9
import NDCSGeneral.Q3.ExtraPart10
import NDCSGeneral.Q3.ExtraPart11
import NDCSGeneral.Q3.ExtraPart12
import NDCSGeneral.Q3.ExtraPart13
import NDCSGeneral.Q3.ExtraPart14
import NDCSGeneral.Q3.ExtraPart15

namespace NDCSGeneral.Q3.Grid
open DP Sieve Three

theorem walk_more {b : Nat} (n : Nat) {u v : Register} (lim : 7+b+n ≤ 262144)
    (h : walk (strip 7 b) fresh = u) (e : walk (segment (7+b) n) u = v) :
    walk (strip 7 (b+n)) fresh = v := by
  have join (X Y : List Nat) (m : Register) : walk (X++Y) m = walk Y (walk X m) := by
    induction X generalizing m with
    | nil => rfl
    | cons p X ih => exact ih (advanceReg p m)
  rw [strip_add,strip_segment lim,join,h,e]

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
theorem extra_walk : walk (strip 7 262137) fresh = reg128 := by
  have h0 : walk (strip 7 0) fresh = reg0 := rfl
  have h1 := walk_more 2041 (by decide) h0 extraBlock0
  have h2 := walk_more 2048 (by decide) h1 extraBlock1
  have h3 := walk_more 2048 (by decide) h2 extraBlock2
  have h4 := walk_more 2048 (by decide) h3 extraBlock3
  have h5 := walk_more 2048 (by decide) h4 extraBlock4
  have h6 := walk_more 2048 (by decide) h5 extraBlock5
  have h7 := walk_more 2048 (by decide) h6 extraBlock6
  have h8 := walk_more 2048 (by decide) h7 extraBlock7
  have h9 := walk_more 2048 (by decide) h8 extraBlock8
  have h10 := walk_more 2048 (by decide) h9 extraBlock9
  have h11 := walk_more 2048 (by decide) h10 extraBlock10
  have h12 := walk_more 2048 (by decide) h11 extraBlock11
  have h13 := walk_more 2048 (by decide) h12 extraBlock12
  have h14 := walk_more 2048 (by decide) h13 extraBlock13
  have h15 := walk_more 2048 (by decide) h14 extraBlock14
  have h16 := walk_more 2048 (by decide) h15 extraBlock15
  have h17 := walk_more 2048 (by decide) h16 extraBlock16
  have h18 := walk_more 2048 (by decide) h17 extraBlock17
  have h19 := walk_more 2048 (by decide) h18 extraBlock18
  have h20 := walk_more 2048 (by decide) h19 extraBlock19
  have h21 := walk_more 2048 (by decide) h20 extraBlock20
  have h22 := walk_more 2048 (by decide) h21 extraBlock21
  have h23 := walk_more 2048 (by decide) h22 extraBlock22
  have h24 := walk_more 2048 (by decide) h23 extraBlock23
  have h25 := walk_more 2048 (by decide) h24 extraBlock24
  have h26 := walk_more 2048 (by decide) h25 extraBlock25
  have h27 := walk_more 2048 (by decide) h26 extraBlock26
  have h28 := walk_more 2048 (by decide) h27 extraBlock27
  have h29 := walk_more 2048 (by decide) h28 extraBlock28
  have h30 := walk_more 2048 (by decide) h29 extraBlock29
  have h31 := walk_more 2048 (by decide) h30 extraBlock30
  have h32 := walk_more 2048 (by decide) h31 extraBlock31
  have h33 := walk_more 2048 (by decide) h32 extraBlock32
  have h34 := walk_more 2048 (by decide) h33 extraBlock33
  have h35 := walk_more 2048 (by decide) h34 extraBlock34
  have h36 := walk_more 2048 (by decide) h35 extraBlock35
  have h37 := walk_more 2048 (by decide) h36 extraBlock36
  have h38 := walk_more 2048 (by decide) h37 extraBlock37
  have h39 := walk_more 2048 (by decide) h38 extraBlock38
  have h40 := walk_more 2048 (by decide) h39 extraBlock39
  have h41 := walk_more 2048 (by decide) h40 extraBlock40
  have h42 := walk_more 2048 (by decide) h41 extraBlock41
  have h43 := walk_more 2048 (by decide) h42 extraBlock42
  have h44 := walk_more 2048 (by decide) h43 extraBlock43
  have h45 := walk_more 2048 (by decide) h44 extraBlock44
  have h46 := walk_more 2048 (by decide) h45 extraBlock45
  have h47 := walk_more 2048 (by decide) h46 extraBlock46
  have h48 := walk_more 2048 (by decide) h47 extraBlock47
  have h49 := walk_more 2048 (by decide) h48 extraBlock48
  have h50 := walk_more 2048 (by decide) h49 extraBlock49
  have h51 := walk_more 2048 (by decide) h50 extraBlock50
  have h52 := walk_more 2048 (by decide) h51 extraBlock51
  have h53 := walk_more 2048 (by decide) h52 extraBlock52
  have h54 := walk_more 2048 (by decide) h53 extraBlock53
  have h55 := walk_more 2048 (by decide) h54 extraBlock54
  have h56 := walk_more 2048 (by decide) h55 extraBlock55
  have h57 := walk_more 2048 (by decide) h56 extraBlock56
  have h58 := walk_more 2048 (by decide) h57 extraBlock57
  have h59 := walk_more 2048 (by decide) h58 extraBlock58
  have h60 := walk_more 2048 (by decide) h59 extraBlock59
  have h61 := walk_more 2048 (by decide) h60 extraBlock60
  have h62 := walk_more 2048 (by decide) h61 extraBlock61
  have h63 := walk_more 2048 (by decide) h62 extraBlock62
  have h64 := walk_more 2048 (by decide) h63 extraBlock63
  have h65 := walk_more 2048 (by decide) h64 extraBlock64
  have h66 := walk_more 2048 (by decide) h65 extraBlock65
  have h67 := walk_more 2048 (by decide) h66 extraBlock66
  have h68 := walk_more 2048 (by decide) h67 extraBlock67
  have h69 := walk_more 2048 (by decide) h68 extraBlock68
  have h70 := walk_more 2048 (by decide) h69 extraBlock69
  have h71 := walk_more 2048 (by decide) h70 extraBlock70
  have h72 := walk_more 2048 (by decide) h71 extraBlock71
  have h73 := walk_more 2048 (by decide) h72 extraBlock72
  have h74 := walk_more 2048 (by decide) h73 extraBlock73
  have h75 := walk_more 2048 (by decide) h74 extraBlock74
  have h76 := walk_more 2048 (by decide) h75 extraBlock75
  have h77 := walk_more 2048 (by decide) h76 extraBlock76
  have h78 := walk_more 2048 (by decide) h77 extraBlock77
  have h79 := walk_more 2048 (by decide) h78 extraBlock78
  have h80 := walk_more 2048 (by decide) h79 extraBlock79
  have h81 := walk_more 2048 (by decide) h80 extraBlock80
  have h82 := walk_more 2048 (by decide) h81 extraBlock81
  have h83 := walk_more 2048 (by decide) h82 extraBlock82
  have h84 := walk_more 2048 (by decide) h83 extraBlock83
  have h85 := walk_more 2048 (by decide) h84 extraBlock84
  have h86 := walk_more 2048 (by decide) h85 extraBlock85
  have h87 := walk_more 2048 (by decide) h86 extraBlock86
  have h88 := walk_more 2048 (by decide) h87 extraBlock87
  have h89 := walk_more 2048 (by decide) h88 extraBlock88
  have h90 := walk_more 2048 (by decide) h89 extraBlock89
  have h91 := walk_more 2048 (by decide) h90 extraBlock90
  have h92 := walk_more 2048 (by decide) h91 extraBlock91
  have h93 := walk_more 2048 (by decide) h92 extraBlock92
  have h94 := walk_more 2048 (by decide) h93 extraBlock93
  have h95 := walk_more 2048 (by decide) h94 extraBlock94
  have h96 := walk_more 2048 (by decide) h95 extraBlock95
  have h97 := walk_more 2048 (by decide) h96 extraBlock96
  have h98 := walk_more 2048 (by decide) h97 extraBlock97
  have h99 := walk_more 2048 (by decide) h98 extraBlock98
  have h100 := walk_more 2048 (by decide) h99 extraBlock99
  have h101 := walk_more 2048 (by decide) h100 extraBlock100
  have h102 := walk_more 2048 (by decide) h101 extraBlock101
  have h103 := walk_more 2048 (by decide) h102 extraBlock102
  have h104 := walk_more 2048 (by decide) h103 extraBlock103
  have h105 := walk_more 2048 (by decide) h104 extraBlock104
  have h106 := walk_more 2048 (by decide) h105 extraBlock105
  have h107 := walk_more 2048 (by decide) h106 extraBlock106
  have h108 := walk_more 2048 (by decide) h107 extraBlock107
  have h109 := walk_more 2048 (by decide) h108 extraBlock108
  have h110 := walk_more 2048 (by decide) h109 extraBlock109
  have h111 := walk_more 2048 (by decide) h110 extraBlock110
  have h112 := walk_more 2048 (by decide) h111 extraBlock111
  have h113 := walk_more 2048 (by decide) h112 extraBlock112
  have h114 := walk_more 2048 (by decide) h113 extraBlock113
  have h115 := walk_more 2048 (by decide) h114 extraBlock114
  have h116 := walk_more 2048 (by decide) h115 extraBlock115
  have h117 := walk_more 2048 (by decide) h116 extraBlock116
  have h118 := walk_more 2048 (by decide) h117 extraBlock117
  have h119 := walk_more 2048 (by decide) h118 extraBlock118
  have h120 := walk_more 2048 (by decide) h119 extraBlock119
  have h121 := walk_more 2048 (by decide) h120 extraBlock120
  have h122 := walk_more 2048 (by decide) h121 extraBlock121
  have h123 := walk_more 2048 (by decide) h122 extraBlock122
  have h124 := walk_more 2048 (by decide) h123 extraBlock123
  have h125 := walk_more 2048 (by decide) h124 extraBlock124
  have h126 := walk_more 2048 (by decide) h125 extraBlock125
  have h127 := walk_more 2048 (by decide) h126 extraBlock126
  have h128 := walk_more 2048 (by decide) h127 extraBlock127
  exact h128

end NDCSGeneral.Q3.Grid
