import NDCSGeneral.Q3.Bridge
import NDCSGeneral.Q3.Band0
import NDCSGeneral.Q3.Band1
import NDCSGeneral.Q3.Band2
import NDCSGeneral.Q3.Band3
import NDCSGeneral.Q3.Band4
import NDCSGeneral.Q3.Band5
import NDCSGeneral.Q3.Band6
import NDCSGeneral.Q3.Band7
import NDCSGeneral.Q3.Band8
import NDCSGeneral.Q3.Band9

namespace NDCSGeneral.Q3.DP
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

theorem bands_pass : series 0 480 = true := by
  have h8 := band0
  have h16 : series 0 16 = true := series_join (i := 0) (n := 8) (m := 8) (j := 8) rfl h8 band8
  have h24 : series 0 24 = true := series_join (i := 0) (n := 16) (m := 8) (j := 16) rfl h16 band16
  have h32 : series 0 32 = true := series_join (i := 0) (n := 24) (m := 8) (j := 24) rfl h24 band24
  have h40 : series 0 40 = true := series_join (i := 0) (n := 32) (m := 8) (j := 32) rfl h32 band32
  have h48 : series 0 48 = true := series_join (i := 0) (n := 40) (m := 8) (j := 40) rfl h40 band40
  have h56 : series 0 56 = true := series_join (i := 0) (n := 48) (m := 8) (j := 48) rfl h48 band48
  have h64 : series 0 64 = true := series_join (i := 0) (n := 56) (m := 8) (j := 56) rfl h56 band56
  have h72 : series 0 72 = true := series_join (i := 0) (n := 64) (m := 8) (j := 64) rfl h64 band64
  have h80 : series 0 80 = true := series_join (i := 0) (n := 72) (m := 8) (j := 72) rfl h72 band72
  have h88 : series 0 88 = true := series_join (i := 0) (n := 80) (m := 8) (j := 80) rfl h80 band80
  have h96 : series 0 96 = true := series_join (i := 0) (n := 88) (m := 8) (j := 88) rfl h88 band88
  have h104 : series 0 104 = true := series_join (i := 0) (n := 96) (m := 8) (j := 96) rfl h96 band96
  have h112 : series 0 112 = true := series_join (i := 0) (n := 104) (m := 8) (j := 104) rfl h104 band104
  have h120 : series 0 120 = true := series_join (i := 0) (n := 112) (m := 8) (j := 112) rfl h112 band112
  have h128 : series 0 128 = true := series_join (i := 0) (n := 120) (m := 8) (j := 120) rfl h120 band120
  have h136 : series 0 136 = true := series_join (i := 0) (n := 128) (m := 8) (j := 128) rfl h128 band128
  have h144 : series 0 144 = true := series_join (i := 0) (n := 136) (m := 8) (j := 136) rfl h136 band136
  have h152 : series 0 152 = true := series_join (i := 0) (n := 144) (m := 8) (j := 144) rfl h144 band144
  have h160 : series 0 160 = true := series_join (i := 0) (n := 152) (m := 8) (j := 152) rfl h152 band152
  have h168 : series 0 168 = true := series_join (i := 0) (n := 160) (m := 8) (j := 160) rfl h160 band160
  have h176 : series 0 176 = true := series_join (i := 0) (n := 168) (m := 8) (j := 168) rfl h168 band168
  have h184 : series 0 184 = true := series_join (i := 0) (n := 176) (m := 8) (j := 176) rfl h176 band176
  have h192 : series 0 192 = true := series_join (i := 0) (n := 184) (m := 8) (j := 184) rfl h184 band184
  have h200 : series 0 200 = true := series_join (i := 0) (n := 192) (m := 8) (j := 192) rfl h192 band192
  have h208 : series 0 208 = true := series_join (i := 0) (n := 200) (m := 8) (j := 200) rfl h200 band200
  have h216 : series 0 216 = true := series_join (i := 0) (n := 208) (m := 8) (j := 208) rfl h208 band208
  have h224 : series 0 224 = true := series_join (i := 0) (n := 216) (m := 8) (j := 216) rfl h216 band216
  have h232 : series 0 232 = true := series_join (i := 0) (n := 224) (m := 8) (j := 224) rfl h224 band224
  have h240 : series 0 240 = true := series_join (i := 0) (n := 232) (m := 8) (j := 232) rfl h232 band232
  have h248 : series 0 248 = true := series_join (i := 0) (n := 240) (m := 8) (j := 240) rfl h240 band240
  have h256 : series 0 256 = true := series_join (i := 0) (n := 248) (m := 8) (j := 248) rfl h248 band248
  have h264 : series 0 264 = true := series_join (i := 0) (n := 256) (m := 8) (j := 256) rfl h256 band256
  have h272 : series 0 272 = true := series_join (i := 0) (n := 264) (m := 8) (j := 264) rfl h264 band264
  have h280 : series 0 280 = true := series_join (i := 0) (n := 272) (m := 8) (j := 272) rfl h272 band272
  have h288 : series 0 288 = true := series_join (i := 0) (n := 280) (m := 8) (j := 280) rfl h280 band280
  have h296 : series 0 296 = true := series_join (i := 0) (n := 288) (m := 8) (j := 288) rfl h288 band288
  have h304 : series 0 304 = true := series_join (i := 0) (n := 296) (m := 8) (j := 296) rfl h296 band296
  have h312 : series 0 312 = true := series_join (i := 0) (n := 304) (m := 8) (j := 304) rfl h304 band304
  have h320 : series 0 320 = true := series_join (i := 0) (n := 312) (m := 8) (j := 312) rfl h312 band312
  have h328 : series 0 328 = true := series_join (i := 0) (n := 320) (m := 8) (j := 320) rfl h320 band320
  have h336 : series 0 336 = true := series_join (i := 0) (n := 328) (m := 8) (j := 328) rfl h328 band328
  have h344 : series 0 344 = true := series_join (i := 0) (n := 336) (m := 8) (j := 336) rfl h336 band336
  have h352 : series 0 352 = true := series_join (i := 0) (n := 344) (m := 8) (j := 344) rfl h344 band344
  have h360 : series 0 360 = true := series_join (i := 0) (n := 352) (m := 8) (j := 352) rfl h352 band352
  have h368 : series 0 368 = true := series_join (i := 0) (n := 360) (m := 8) (j := 360) rfl h360 band360
  have h376 : series 0 376 = true := series_join (i := 0) (n := 368) (m := 8) (j := 368) rfl h368 band368
  have h384 : series 0 384 = true := series_join (i := 0) (n := 376) (m := 8) (j := 376) rfl h376 band376
  have h392 : series 0 392 = true := series_join (i := 0) (n := 384) (m := 8) (j := 384) rfl h384 band384
  have h400 : series 0 400 = true := series_join (i := 0) (n := 392) (m := 8) (j := 392) rfl h392 band392
  have h408 : series 0 408 = true := series_join (i := 0) (n := 400) (m := 8) (j := 400) rfl h400 band400
  have h416 : series 0 416 = true := series_join (i := 0) (n := 408) (m := 8) (j := 408) rfl h408 band408
  have h424 : series 0 424 = true := series_join (i := 0) (n := 416) (m := 8) (j := 416) rfl h416 band416
  have h432 : series 0 432 = true := series_join (i := 0) (n := 424) (m := 8) (j := 424) rfl h424 band424
  have h440 : series 0 440 = true := series_join (i := 0) (n := 432) (m := 8) (j := 432) rfl h432 band432
  have h448 : series 0 448 = true := series_join (i := 0) (n := 440) (m := 8) (j := 440) rfl h440 band440
  have h456 : series 0 456 = true := series_join (i := 0) (n := 448) (m := 8) (j := 448) rfl h448 band448
  have h464 : series 0 464 = true := series_join (i := 0) (n := 456) (m := 8) (j := 456) rfl h456 band456
  have h472 : series 0 472 = true := series_join (i := 0) (n := 464) (m := 8) (j := 464) rfl h464 band464
  have h480 : series 0 480 = true := series_join (i := 0) (n := 472) (m := 8) (j := 472) rfl h472 band472
  exact h480

end NDCSGeneral.Q3.DP
