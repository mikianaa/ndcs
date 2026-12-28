import NDCSGeneral.Q3.EmptyRun0
import NDCSGeneral.Q3.EmptyRun1
import NDCSGeneral.Q3.EmptyRun2
import NDCSGeneral.Q3.EmptyRun3
import NDCSGeneral.Q3.EmptyRun4
import NDCSGeneral.Q3.EmptyRun5
import NDCSGeneral.Q3.EmptyRun6
import NDCSGeneral.Q3.EmptyRun7
import NDCSGeneral.Q3.EmptyRun8
import NDCSGeneral.Q3.EmptyRun9
import NDCSGeneral.Q3.EmptyRun10
import NDCSGeneral.Q3.EmptyRun11
import NDCSGeneral.Q3.EmptyRun12
import NDCSGeneral.Q3.EmptyRun13
import NDCSGeneral.Q3.EmptyRun14
import NDCSGeneral.Q3.EmptyRun15
import NDCSGeneral.Q3.EmptyRun16
import NDCSGeneral.Q3.EmptyRun17
import NDCSGeneral.Q3.EmptyRun18
import NDCSGeneral.Q3.EmptyRun19
import NDCSGeneral.Q3.EmptyRun20

namespace NDCSGeneral.Q3.Twelve
open DP Sieve Three Cells
set_option maxRecDepth 35000
set_option maxHeartbeats 12000000

theorem full_more {n c z : Nat} {x y : State} (lim : 4096+n+2048 ≤ 262144)
    (prev : run schedule fullFee lastBin 16 (strip 4096 n) cell2 = (c,x))
    (part : run schedule fullFee lastBin 16 (segment (4096+n) 2048) x = (z,y)) :
    run schedule fullFee lastBin 16 (strip 4096 (n+2048)) cell2 = (c+z,y) := by
  rw [strip_add,strip_segment lim,run_join,prev]
  dsimp only
  rw [part]

def totalFee := 198730039280574799593149954190568319

theorem full_run :
    run schedule fullFee lastBin 16 late cell2 = (totalFee,cell128) := by
  have f2 : run schedule fullFee lastBin 16 (strip 4096 0) cell2 = (0,cell2) := rfl
  have f3 := full_more (by decide) f2 fullBlock2
  have f4 := full_more (by decide) f3 fullBlock3
  have f5 := full_more (by decide) f4 fullBlock4
  have f6 := full_more (by decide) f5 fullBlock5
  have f7 := full_more (by decide) f6 fullBlock6
  have f8 := full_more (by decide) f7 fullBlock7
  have f9 := full_more (by decide) f8 fullBlock8
  have f10 := full_more (by decide) f9 fullBlock9
  have f11 := full_more (by decide) f10 fullBlock10
  have f12 := full_more (by decide) f11 fullBlock11
  have f13 := full_more (by decide) f12 fullBlock12
  have f14 := full_more (by decide) f13 fullBlock13
  have f15 := full_more (by decide) f14 fullBlock14
  have f16 := full_more (by decide) f15 fullBlock15
  have f17 := full_more (by decide) f16 fullBlock16
  have f18 := full_more (by decide) f17 fullBlock17
  have f19 := full_more (by decide) f18 fullBlock18
  have f20 := full_more (by decide) f19 fullBlock19
  have f21 := full_more (by decide) f20 fullBlock20
  have f22 := full_more (by decide) f21 fullBlock21
  have f23 := full_more (by decide) f22 fullBlock22
  have f24 := full_more (by decide) f23 fullBlock23
  have f25 := full_more (by decide) f24 fullBlock24
  have f26 := full_more (by decide) f25 fullBlock25
  have f27 := full_more (by decide) f26 fullBlock26
  have f28 := full_more (by decide) f27 fullBlock27
  have f29 := full_more (by decide) f28 fullBlock28
  have f30 := full_more (by decide) f29 fullBlock29
  have f31 := full_more (by decide) f30 fullBlock30
  have f32 := full_more (by decide) f31 fullBlock31
  have f33 := full_more (by decide) f32 fullBlock32
  have f34 := full_more (by decide) f33 fullBlock33
  have f35 := full_more (by decide) f34 fullBlock34
  have f36 := full_more (by decide) f35 fullBlock35
  have f37 := full_more (by decide) f36 fullBlock36
  have f38 := full_more (by decide) f37 fullBlock37
  have f39 := full_more (by decide) f38 fullBlock38
  have f40 := full_more (by decide) f39 fullBlock39
  have f41 := full_more (by decide) f40 fullBlock40
  have f42 := full_more (by decide) f41 fullBlock41
  have f43 := full_more (by decide) f42 fullBlock42
  have f44 := full_more (by decide) f43 fullBlock43
  have f45 := full_more (by decide) f44 fullBlock44
  have f46 := full_more (by decide) f45 fullBlock45
  have f47 := full_more (by decide) f46 fullBlock46
  have f48 := full_more (by decide) f47 fullBlock47
  have f49 := full_more (by decide) f48 fullBlock48
  have f50 := full_more (by decide) f49 fullBlock49
  have f51 := full_more (by decide) f50 fullBlock50
  have f52 := full_more (by decide) f51 fullBlock51
  have f53 := full_more (by decide) f52 fullBlock52
  have f54 := full_more (by decide) f53 fullBlock53
  have f55 := full_more (by decide) f54 fullBlock54
  have f56 := full_more (by decide) f55 fullBlock55
  have f57 := full_more (by decide) f56 fullBlock56
  have f58 := full_more (by decide) f57 fullBlock57
  have f59 := full_more (by decide) f58 fullBlock58
  have f60 := full_more (by decide) f59 fullBlock59
  have f61 := full_more (by decide) f60 fullBlock60
  have f62 := full_more (by decide) f61 fullBlock61
  have f63 := full_more (by decide) f62 fullBlock62
  have f64 := full_more (by decide) f63 fullBlock63
  have f65 := full_more (by decide) f64 fullBlock64
  have f66 := full_more (by decide) f65 fullBlock65
  have f67 := full_more (by decide) f66 fullBlock66
  have f68 := full_more (by decide) f67 fullBlock67
  have f69 := full_more (by decide) f68 fullBlock68
  have f70 := full_more (by decide) f69 fullBlock69
  have f71 := full_more (by decide) f70 fullBlock70
  have f72 := full_more (by decide) f71 fullBlock71
  have f73 := full_more (by decide) f72 fullBlock72
  have f74 := full_more (by decide) f73 fullBlock73
  have f75 := full_more (by decide) f74 fullBlock74
  have f76 := full_more (by decide) f75 fullBlock75
  have f77 := full_more (by decide) f76 fullBlock76
  have f78 := full_more (by decide) f77 fullBlock77
  have f79 := full_more (by decide) f78 fullBlock78
  have f80 := full_more (by decide) f79 fullBlock79
  have f81 := full_more (by decide) f80 fullBlock80
  have f82 := full_more (by decide) f81 fullBlock81
  have f83 := full_more (by decide) f82 fullBlock82
  have f84 := full_more (by decide) f83 fullBlock83
  have f85 := full_more (by decide) f84 fullBlock84
  have f86 := full_more (by decide) f85 fullBlock85
  have f87 := full_more (by decide) f86 fullBlock86
  have f88 := full_more (by decide) f87 fullBlock87
  have f89 := full_more (by decide) f88 fullBlock88
  have f90 := full_more (by decide) f89 fullBlock89
  have f91 := full_more (by decide) f90 fullBlock90
  have f92 := full_more (by decide) f91 fullBlock91
  have f93 := full_more (by decide) f92 fullBlock92
  have f94 := full_more (by decide) f93 fullBlock93
  have f95 := full_more (by decide) f94 fullBlock94
  have f96 := full_more (by decide) f95 fullBlock95
  have f97 := full_more (by decide) f96 fullBlock96
  have f98 := full_more (by decide) f97 fullBlock97
  have f99 := full_more (by decide) f98 fullBlock98
  have f100 := full_more (by decide) f99 fullBlock99
  have f101 := full_more (by decide) f100 fullBlock100
  have f102 := full_more (by decide) f101 fullBlock101
  have f103 := full_more (by decide) f102 fullBlock102
  have f104 := full_more (by decide) f103 fullBlock103
  have f105 := full_more (by decide) f104 fullBlock104
  have f106 := full_more (by decide) f105 fullBlock105
  have f107 := full_more (by decide) f106 fullBlock106
  have f108 := full_more (by decide) f107 fullBlock107
  have f109 := full_more (by decide) f108 fullBlock108
  have f110 := full_more (by decide) f109 fullBlock109
  have f111 := full_more (by decide) f110 fullBlock110
  have f112 := full_more (by decide) f111 fullBlock111
  have f113 := full_more (by decide) f112 fullBlock112
  have f114 := full_more (by decide) f113 fullBlock113
  have f115 := full_more (by decide) f114 fullBlock114
  have f116 := full_more (by decide) f115 fullBlock115
  have f117 := full_more (by decide) f116 fullBlock116
  have f118 := full_more (by decide) f117 fullBlock117
  have f119 := full_more (by decide) f118 fullBlock118
  have f120 := full_more (by decide) f119 fullBlock119
  have f121 := full_more (by decide) f120 fullBlock120
  have f122 := full_more (by decide) f121 fullBlock121
  have f123 := full_more (by decide) f122 fullBlock122
  have f124 := full_more (by decide) f123 fullBlock123
  have f125 := full_more (by decide) f124 fullBlock124
  have f126 := full_more (by decide) f125 fullBlock125
  have f127 := full_more (by decide) f126 fullBlock126
  have f128 := full_more (by decide) f127 fullBlock127
  exact f128

theorem full_late :
    weight*mass schedule early.reverse (bill schedule (byCount fullFee) late) ≤
      den schedule early * den schedule late * totalFee := by
  have h := (prefix_bound (g := sixFee) (c := 36) (initial (τ := schedule)
    (W := weight) (k := lastBin)) (valid_schedule 5 4091) (fun p _ j _ => six_cap p j)).2
  rw [List.append_nil,show run schedule sixFee lastBin 36 (strip 5 4091) _ = _ from early_run] at h
  have v := prefix_bound (g := fullFee) (c := 16) h (valid_schedule 4096 258048)
    (fun p _ j _ => full_cap p j)
  rw [den_reverse,show run schedule fullFee lastBin 16 (strip 4096 258048) _ = _ from full_run] at v
  exact v.1

end NDCSGeneral.Q3.Twelve
