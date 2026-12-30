import NDCSGeneral.Q3.LastBlock0
import NDCSGeneral.Q3.LastBlock1
import NDCSGeneral.Q3.LastBlock2
import NDCSGeneral.Q3.LastBlock3
import NDCSGeneral.Q3.LastBlock4
import NDCSGeneral.Q3.LastBlock5
import NDCSGeneral.Q3.LastBlock6
import NDCSGeneral.Q3.LastBlock7
import NDCSGeneral.Q3.LastBlock8
import NDCSGeneral.Q3.LastBlock9
import NDCSGeneral.Q3.LastBlock10
import NDCSGeneral.Q3.LastBlock11
import NDCSGeneral.Q3.LastBlock12
import NDCSGeneral.Q3.LastBlock13
import NDCSGeneral.Q3.LastBlock14
import NDCSGeneral.Q3.LastBlock15

namespace NDCSGeneral.Q3.Thirteen
open DP Sieve Three Cells
set_option maxHeartbeats 16000000
set_option maxRecDepth 48000

theorem charge_more {b n m z a : Nat} {s t u : State} (lim : b+n+m ≤ 262144)
    (prev : run schedule maxFee lastBin 4 (strip b n) s = (a,t))
    (part : run schedule maxFee lastBin 4 (segment (b+n) m) t = (z,u)) :
    run schedule maxFee lastBin 4 (strip b (n+m)) s = (a+z,u) := by
  rw [strip_add,strip_segment lim,run_join,prev]
  dsimp only
  rw [part]

noncomputable def beginList := strip 4 16380
noncomputable def endList := strip 16384 245760
noncomputable def span := strip 4 262140
def endTotal := 20156868685173656118183951538728984
theorem runs : (∃ z, run schedule maxFee lastBin 4 beginList (start weight lastBin) = (z,snap8)) ∧
    run schedule maxFee lastBin 4 endList snap8 = (endTotal,snap128) := by
  have f0 : run schedule maxFee lastBin 4 (strip 4 0) (start weight lastBin) = (0,(start weight lastBin)) := rfl
  have f1 := charge_more (by decide) f0 charge0
  have f2 := charge_more (by decide) f1 charge1
  have f3 := charge_more (by decide) f2 charge2
  have f4 := charge_more (by decide) f3 charge3
  have f5 := charge_more (by decide) f4 charge4
  have f6 := charge_more (by decide) f5 charge5
  have f7 := charge_more (by decide) f6 charge6
  have f8 := charge_more (by decide) f7 charge7
  have small := f8
  clear f8
  have f8 : run schedule maxFee lastBin 4 (strip 16384 0) snap8_start = (0,snap8_start) := rfl
  have f9 := charge_more (by decide) f8 charge8
  have f10 := charge_more (by decide) f9 charge9
  have f11 := charge_more (by decide) f10 charge10
  have f12 := charge_more (by decide) f11 charge11
  have f13 := charge_more (by decide) f12 charge12
  have f14 := charge_more (by decide) f13 charge13
  have f15 := charge_more (by decide) f14 charge14
  have f16 := charge_more (by decide) f15 charge15
  have f17 := charge_more (by decide) f16 charge16
  have f18 := charge_more (by decide) f17 charge17
  have f19 := charge_more (by decide) f18 charge18
  have f20 := charge_more (by decide) f19 charge19
  have f21 := charge_more (by decide) f20 charge20
  have f22 := charge_more (by decide) f21 charge21
  have f23 := charge_more (by decide) f22 charge22
  have f24 := charge_more (by decide) f23 charge23
  have f25 := charge_more (by decide) f24 charge24
  have f26 := charge_more (by decide) f25 charge25
  have f27 := charge_more (by decide) f26 charge26
  have f28 := charge_more (by decide) f27 charge27
  have f29 := charge_more (by decide) f28 charge28
  have f30 := charge_more (by decide) f29 charge29
  have f31 := charge_more (by decide) f30 charge30
  have f32 := charge_more (by decide) f31 charge31
  have f33 := charge_more (by decide) f32 charge32
  have f34 := charge_more (by decide) f33 charge33
  have f35 := charge_more (by decide) f34 charge34
  have f36 := charge_more (by decide) f35 charge35
  have f37 := charge_more (by decide) f36 charge36
  have f38 := charge_more (by decide) f37 charge37
  have f39 := charge_more (by decide) f38 charge38
  have f40 := charge_more (by decide) f39 charge39
  have f41 := charge_more (by decide) f40 charge40
  have f42 := charge_more (by decide) f41 charge41
  have f43 := charge_more (by decide) f42 charge42
  have f44 := charge_more (by decide) f43 charge43
  have f45 := charge_more (by decide) f44 charge44
  have f46 := charge_more (by decide) f45 charge45
  have f47 := charge_more (by decide) f46 charge46
  have f48 := charge_more (by decide) f47 charge47
  have f49 := charge_more (by decide) f48 charge48
  have f50 := charge_more (by decide) f49 charge49
  have f51 := charge_more (by decide) f50 charge50
  have f52 := charge_more (by decide) f51 charge51
  have f53 := charge_more (by decide) f52 charge52
  have f54 := charge_more (by decide) f53 charge53
  have f55 := charge_more (by decide) f54 charge54
  have f56 := charge_more (by decide) f55 charge55
  have f57 := charge_more (by decide) f56 charge56
  have f58 := charge_more (by decide) f57 charge57
  have f59 := charge_more (by decide) f58 charge58
  have f60 := charge_more (by decide) f59 charge59
  have f61 := charge_more (by decide) f60 charge60
  have f62 := charge_more (by decide) f61 charge61
  have f63 := charge_more (by decide) f62 charge62
  have f64 := charge_more (by decide) f63 charge63
  have f65 := charge_more (by decide) f64 charge64
  have f66 := charge_more (by decide) f65 charge65
  have f67 := charge_more (by decide) f66 charge66
  have f68 := charge_more (by decide) f67 charge67
  have f69 := charge_more (by decide) f68 charge68
  have f70 := charge_more (by decide) f69 charge69
  have f71 := charge_more (by decide) f70 charge70
  have f72 := charge_more (by decide) f71 charge71
  have f73 := charge_more (by decide) f72 charge72
  have f74 := charge_more (by decide) f73 charge73
  have f75 := charge_more (by decide) f74 charge74
  have f76 := charge_more (by decide) f75 charge75
  have f77 := charge_more (by decide) f76 charge76
  have f78 := charge_more (by decide) f77 charge77
  have f79 := charge_more (by decide) f78 charge78
  have f80 := charge_more (by decide) f79 charge79
  have f81 := charge_more (by decide) f80 charge80
  have f82 := charge_more (by decide) f81 charge81
  have f83 := charge_more (by decide) f82 charge82
  have f84 := charge_more (by decide) f83 charge83
  have f85 := charge_more (by decide) f84 charge84
  have f86 := charge_more (by decide) f85 charge85
  have f87 := charge_more (by decide) f86 charge86
  have f88 := charge_more (by decide) f87 charge87
  have f89 := charge_more (by decide) f88 charge88
  have f90 := charge_more (by decide) f89 charge89
  have f91 := charge_more (by decide) f90 charge90
  have f92 := charge_more (by decide) f91 charge91
  have f93 := charge_more (by decide) f92 charge92
  have f94 := charge_more (by decide) f93 charge93
  have f95 := charge_more (by decide) f94 charge94
  have f96 := charge_more (by decide) f95 charge95
  have f97 := charge_more (by decide) f96 charge96
  have f98 := charge_more (by decide) f97 charge97
  have f99 := charge_more (by decide) f98 charge98
  have f100 := charge_more (by decide) f99 charge99
  have f101 := charge_more (by decide) f100 charge100
  have f102 := charge_more (by decide) f101 charge101
  have f103 := charge_more (by decide) f102 charge102
  have f104 := charge_more (by decide) f103 charge103
  have f105 := charge_more (by decide) f104 charge104
  have f106 := charge_more (by decide) f105 charge105
  have f107 := charge_more (by decide) f106 charge106
  have f108 := charge_more (by decide) f107 charge107
  have f109 := charge_more (by decide) f108 charge108
  have f110 := charge_more (by decide) f109 charge109
  have f111 := charge_more (by decide) f110 charge110
  have f112 := charge_more (by decide) f111 charge111
  have f113 := charge_more (by decide) f112 charge112
  have f114 := charge_more (by decide) f113 charge113
  have f115 := charge_more (by decide) f114 charge114
  have f116 := charge_more (by decide) f115 charge115
  have f117 := charge_more (by decide) f116 charge116
  have f118 := charge_more (by decide) f117 charge117
  have f119 := charge_more (by decide) f118 charge118
  have f120 := charge_more (by decide) f119 charge119
  have f121 := charge_more (by decide) f120 charge120
  have f122 := charge_more (by decide) f121 charge121
  have f123 := charge_more (by decide) f122 charge122
  have f124 := charge_more (by decide) f123 charge123
  have f125 := charge_more (by decide) f124 charge124
  have f126 := charge_more (by decide) f125 charge125
  have f127 := charge_more (by decide) f126 charge126
  have f128 := charge_more (by decide) f127 charge127
  exact ⟨⟨_,small⟩,f128⟩

end NDCSGeneral.Q3.Thirteen
