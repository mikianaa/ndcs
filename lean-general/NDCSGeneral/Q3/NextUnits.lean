import NDCSGeneral.Q3.NextBase

namespace NDCSGeneral.Q3.Next
open DP Sieve Three Grid Pure Tail After
set_option maxHeartbeats 3000000
set_option maxRecDepth 14000

theorem units (m c : Nat) (le : c ≤ 40) :
    Priced (strip 13 (1048563+m)) c (DP.read amounts c) := by
  have split : strip 13 (1048563+m) = [17,19,23] ++ (route ++ strip 1048576 m) := by
    have a : strip 13 10 = [17,19,23] := by rw [strip_segment (by decide)]; decide +kernel
    rw [show 1048563+m=10+(1048553+m) by omega, strip_add,a]
    exact congrArg ([17,19,23] ++ ·) (strip_add 23 1048553 m)
  rw [split]
  have h3_0 : Priced ([] ++ (route ++ strip 1048576 m)) 0 0 :=
    start m _ _ (by decide) (by decide +kernel)
  have h2_0 : Priced ([23] ++ (route ++ strip 1048576 m)) 0 0 :=
    prepend 23 _ h3_0 h3_0 (by decide +kernel)
  have h1_0 : Priced ([19, 23] ++ (route ++ strip 1048576 m)) 0 0 :=
    prepend 19 _ h2_0 h2_0 (by decide +kernel)
  have h0_0 : Priced ([17, 19, 23] ++ (route ++ strip 1048576 m)) 0 0 :=
    prepend 17 _ h1_0 h1_0 (by decide +kernel)
  have h3_1 : Priced ([] ++ (route ++ strip 1048576 m)) 1 244244401642451014491692015828361 :=
    start m _ _ (by decide) (by decide +kernel)
  have h3_2 : Priced ([] ++ (route ++ strip 1048576 m)) 2 3148767951963521008972042493099442 :=
    start m _ _ (by decide) (by decide +kernel)
  have h2_1 : Priced ([23] ++ (route ++ strip 1048576 m)) 1 415098728131925720049359690961954 :=
    prepend 23 _ h3_1 h3_2 (by decide +kernel)
  have h3_4 : Priced ([] ++ (route ++ strip 1048576 m)) 4 39066061880831860313335383337882599 :=
    start m _ _ (by decide) (by decide +kernel)
  have h2_2 : Priced ([23] ++ (route ++ strip 1048576 m)) 2 5261549947779305673934591954557275 :=
    prepend 23 _ h3_2 h3_4 (by decide +kernel)
  have h1_1 : Priced ([19, 23] ++ (route ++ strip 1048576 m)) 1 787902668104801101117454480469287 :=
    prepend 19 _ h2_1 h2_2 (by decide +kernel)
  have h3_8 : Priced ([] ++ (route ++ strip 1048576 m)) 8 443050165001181291912787112279030483 :=
    start m _ _ (by decide) (by decide +kernel)
  have h2_4 : Priced ([23] ++ (route ++ strip 1048576 m)) 4 62829832652617120995656073275597181 :=
    prepend 23 _ h3_4 h3_8 (by decide +kernel)
  have h1_2 : Priced ([19, 23] ++ (route ++ strip 1048576 m)) 2 9689879386612983775605475133098807 :=
    prepend 19 _ h2_2 h2_4 (by decide +kernel)
  have h0_1 : Priced ([17, 19, 23] ++ (route ++ strip 1048576 m)) 1 1529734061313816323991456201521747 :=
    prepend 17 _ h1_1 h1_2 (by decide +kernel)
  have h3_16 : Priced ([] ++ (route ++ strip 1048576 m)) 16 4058332767309598769050594575142062846 :=
    start m _ _ (by decide) (by decide +kernel)
  have h2_8 : Priced ([23] ++ (route ++ strip 1048576 m)) 8 773360906313441143509128727741561799 :=
    prepend 23 _ h3_8 h3_16 (by decide +kernel)
  have h1_4 : Priced ([19, 23] ++ (route ++ strip 1048576 m)) 4 117486069088065122727461662080671383 :=
    prepend 19 _ h2_4 h2_8 (by decide +kernel)
  have h0_2 : Priced ([17, 19, 23] ++ (route ++ strip 1048576 m)) 2 18672895195067328688260157378729855 :=
    prepend 17 _ h1_2 h1_4 (by decide +kernel)
  have h3_3 : Priced ([] ++ (route ++ strip 1048576 m)) 3 12370452408904321677702535045721343 :=
    start m _ _ (by decide) (by decide +kernel)
  have h3_6 : Priced ([] ++ (route ++ strip 1048576 m)) 6 149356114201484621838138208542027978 :=
    start m _ _ (by decide) (by decide +kernel)
  have h2_3 : Priced ([23] ++ (route ++ strip 1048576 m)) 3 20428432514350221687139927604327616 :=
    prepend 23 _ h3_3 h3_6 (by decide +kernel)
  have h3_12 : Priced ([] ++ (route ++ strip 1048576 m)) 12 1605257517896043350859966983812350733 :=
    start m _ _ (by decide) (by decide +kernel)
  have h2_6 : Priced ([23] ++ (route ++ strip 1048576 m)) 6 234997373242341017662951665910870493 :=
    prepend 23 _ h3_6 h3_12 (by decide +kernel)
  have h1_3 : Priced ([19, 23] ++ (route ++ strip 1048576 m)) 3 36933735647272590608356215166369376 :=
    prepend 19 _ h2_3 h2_6 (by decide +kernel)
  have h3_24 : Priced ([] ++ (route ++ strip 1048576 m)) 24 10330079899025094312696662473062792114 :=
    start m _ _ (by decide) (by decide +kernel)
  have h2_12 : Priced ([23] ++ (route ++ strip 1048576 m)) 12 2471423540315399289791537306709435521 :=
    prepend 23 _ h3_12 h3_24 (by decide +kernel)
  have h1_6 : Priced ([19, 23] ++ (route ++ strip 1048576 m)) 6 407030155324883961672842869049221649 :=
    prepend 19 _ h2_6 h2_12 (by decide +kernel)
  have h0_3 : Priced ([17, 19, 23] ++ (route ++ strip 1048576 m)) 3 67775103953740204863730102989940399 :=
    prepend 17 _ h1_3 h1_6 (by decide +kernel)
  have h3_32 : Priced ([] ++ (route ++ strip 1048576 m)) 32 19361299162460847231288777716051585270 :=
    start m _ _ (by decide) (by decide +kernel)
  have h2_16 : Priced ([23] ++ (route ++ strip 1048576 m)) 16 5546742555259672208005781818724975930 :=
    prepend 23 _ h3_16 h3_32 (by decide +kernel)
  have h1_8 : Priced ([19, 23] ++ (route ++ strip 1048576 m)) 8 1294390263924689686931948196278747502 :=
    prepend 19 _ h2_8 h2_16 (by decide +kernel)
  have h0_4 : Priced ([17, 19, 23] ++ (route ++ strip 1048576 m)) 4 215561418657783836411168873263844393 :=
    prepend 17 _ h1_4 h1_8 (by decide +kernel)
  have h3_5 : Priced ([] ++ (route ++ strip 1048576 m)) 5 66458343275012430796060845170319545 :=
    start m _ _ (by decide) (by decide +kernel)
  have h3_10 : Priced ([] ++ (route ++ strip 1048576 m)) 10 741537242348974639093512413481772221 :=
    start m _ _ (by decide) (by decide +kernel)
  have h2_5 : Priced ([23] ++ (route ++ strip 1048576 m)) 5 106168866749951384225322702129816762 :=
    prepend 23 _ h3_5 h3_10 (by decide +kernel)
  have h3_20 : Priced ([] ++ (route ++ strip 1048576 m)) 20 6540259374782764478466799907178616569 :=
    start m _ _ (by decide) (by decide +kernel)
  have h2_10 : Priced ([23] ++ (route ++ strip 1048576 m)) 10 1317932661903903453174294030758057183 :=
    prepend 23 _ h3_10 h3_20 (by decide +kernel)
  have h1_5 : Priced ([19, 23] ++ (route ++ strip 1048576 m)) 5 199381466377178466452166650485835256 :=
    prepend 19 _ h2_5 h2_10 (by decide +kernel)
  have h3_40 : Priced ([] ++ (route ++ strip 1048576 m)) 40 28545172202522007308661663826776350990 :=
    start m _ _ (by decide) (by decide +kernel)
  have h2_20 : Priced ([23] ++ (route ++ strip 1048576 m)) 20 8658195423473308174360615431860836241 :=
    prepend 23 _ h3_20 h3_40 (by decide +kernel)
  have h1_10 : Priced ([19, 23] ++ (route ++ strip 1048576 m)) 10 2190260566640011508650164907765963265 :=
    prepend 19 _ h2_10 h2_20 (by decide +kernel)
  have h0_5 : Priced ([17, 19, 23] ++ (route ++ strip 1048576 m)) 5 365288058065747886635333171925845924 :=
    prepend 17 _ h1_5 h1_10 (by decide +kernel)
  have h3_48 : Priced ([] ++ (route ++ strip 1048576 m)) 48 40784595886790300760261201840676447947 :=
    start m _ _ (by decide) (by decide +kernel)
  have h2_24 : Priced ([23] ++ (route ++ strip 1048576 m)) 24 13180345545364224103729870671157713046 :=
    prepend 23 _ h3_24 h3_48 (by decide +kernel)
  have h1_12 : Priced ([19, 23] ++ (route ++ strip 1048576 m)) 12 3756725233011462737017562950128533793 :=
    prepend 19 _ h2_12 h2_24 (by decide +kernel)
  have h0_6 : Priced ([17, 19, 23] ++ (route ++ strip 1048576 m)) 6 769504745132098859618236209139164328 :=
    prepend 17 _ h1_6 h1_12 (by decide +kernel)
  have h3_7 : Priced ([] ++ (route ++ strip 1048576 m)) 7 295976574961770107948241306497454231 :=
    start m _ _ (by decide) (by decide +kernel)
  have h3_14 : Priced ([] ++ (route ++ strip 1048576 m)) 14 2830287090981154708032164139874973568 :=
    start m _ _ (by decide) (by decide +kernel)
  have h2_7 : Priced ([23] ++ (route ++ strip 1048576 m)) 7 503877193551145672659060296696131840 :=
    prepend 23 _ h3_7 h3_14 (by decide +kernel)
  have h3_28 : Priced ([] ++ (route ++ strip 1048576 m)) 28 14836244508824467966145168001633147998 :=
    start m _ _ (by decide) (by decide +kernel)
  have h2_14 : Priced ([23] ++ (route ++ strip 1048576 m)) 14 4007108115560173134979987896448983829 :=
    prepend 23 _ h3_14 h3_28 (by decide +kernel)
  have h1_7 : Priced ([19, 23] ++ (route ++ strip 1048576 m)) 7 850279572167224708222208573600197378 :=
    prepend 19 _ h2_7 h2_14 (by decide +kernel)
  have h3_56 : Priced ([] ++ (route ++ strip 1048576 m)) 56 54556696458024768299063919722311796564 :=
    start m _ _ (by decide) (by decide +kernel)
  have h2_28 : Priced ([23] ++ (route ++ strip 1048576 m)) 28 18466859329365662103375682808731892032 :=
    prepend 23 _ h3_28 h3_56 (by decide +kernel)
  have h1_14 : Priced ([19, 23] ++ (route ++ strip 1048576 m)) 14 5734781285852903055625810582009207537 :=
    prepend 19 _ h2_14 h2_28 (by decide +kernel)
  have h0_7 : Priced ([17, 19, 23] ++ (route ++ strip 1048576 m)) 7 1423988048307697903839175407634281558 :=
    prepend 17 _ h1_7 h1_14 (by decide +kernel)
  have h3_64 : Priced ([] ++ (route ++ strip 1048576 m)) 64 68442237304159023217895238254722222408 :=
    start m _ _ (by decide) (by decide +kernel)
  have h2_32 : Priced ([23] ++ (route ++ strip 1048576 m)) 32 23777824935501916406971510688914563926 :=
    prepend 23 _ h3_32 h3_64 (by decide +kernel)
  have h1_16 : Priced ([19, 23] ++ (route ++ strip 1048576 m)) 16 7718364276816767915618530193354944238 :=
    prepend 19 _ h2_16 h2_32 (by decide +kernel)
  have h0_8 : Priced ([17, 19, 23] ++ (route ++ strip 1048576 m)) 8 2079721431665696205989163362701763897 :=
    prepend 17 _ h1_8 h1_16 (by decide +kernel)
  have h3_9 : Priced ([] ++ (route ++ strip 1048576 m)) 9 591903135617430864598652859359681542 :=
    start m _ _ (by decide) (by decide +kernel)
  have h3_18 : Priced ([] ++ (route ++ strip 1048576 m)) 18 5296848369970641257724598664009231312 :=
    start m _ _ (by decide) (by decide +kernel)
  have h2_9 : Priced ([23] ++ (route ++ strip 1048576 m)) 9 1045135208226443240664884965515537411 :=
    prepend 23 _ h3_9 h3_18 (by decide +kernel)
  have h3_36 : Priced ([] ++ (route ++ strip 1048576 m)) 36 23938920954666726003336125804446225369 :=
    start m _ _ (by decide) (by decide +kernel)
  have h2_18 : Priced ([23] ++ (route ++ strip 1048576 m)) 18 7099323227893940360407629672270230963 :=
    prepend 23 _ h3_18 h3_36 (by decide +kernel)
  have h1_9 : Priced ([19, 23] ++ (route ++ strip 1048576 m)) 9 1741611209739327634491249942958206146 :=
    prepend 19 _ h2_9 h2_18 (by decide +kernel)
  have h3_72 : Priced ([] ++ (route ++ strip 1048576 m)) 72 82561330208761231683623788249601079423 :=
    start m _ _ (by decide) (by decide +kernel)
  have h2_36 : Priced ([23] ++ (route ++ strip 1048576 m)) 36 29152003851966402808058929477690628549 :=
    prepend 23 _ h3_36 h3_72 (by decide +kernel)
  have h1_18 : Priced ([19, 23] ++ (route ++ strip 1048576 m)) 18 9718760198976437471765421964994876932 :=
    prepend 19 _ h2_18 h2_36 (by decide +kernel)
  have h0_9 : Priced ([17, 19, 23] ++ (route ++ strip 1048576 m)) 9 2739706958842420120930764278127928712 :=
    prepend 17 _ h1_9 h1_18 (by decide +kernel)
  have h3_80 : Priced ([] ++ (route ++ strip 1048576 m)) 80 96840431751561057060431580852803506688 :=
    start m _ _ (by decide) (by decide +kernel)
  have h2_40 : Priced ([23] ++ (route ++ strip 1048576 m)) 40 34562540411289010235236364828307360149 :=
    prepend 23 _ h3_40 h3_80 (by decide +kernel)
  have h1_20 : Priced ([19, 23] ++ (route ++ strip 1048576 m)) 20 11727760422536054486735673077741338081 :=
    prepend 19 _ h2_20 h2_40 (by decide +kernel)
  have h0_10 : Priced ([17, 19, 23] ++ (route ++ strip 1048576 m)) 10 3401718887964681756823957255263911167 :=
    prepend 17 _ h1_10 h1_20 (by decide +kernel)
  have h3_11 : Priced ([] ++ (route ++ strip 1048576 m)) 11 1173018590774419033657479848866356980 :=
    start m _ _ (by decide) (by decide +kernel)
  have h3_22 : Priced ([] ++ (route ++ strip 1048576 m)) 22 8432800996239896332279804073009665267 :=
    start m _ _ (by decide) (by decide +kernel)
  have h2_11 : Priced ([23] ++ (route ++ strip 1048576 m)) 11 1894182261684152992399969509110080997 :=
    prepend 23 _ h3_11 h3_22 (by decide +kernel)
  have h3_44 : Priced ([] ++ (route ++ strip 1048576 m)) 44 34650898081194419136957495269832288231 :=
    start m _ _ (by decide) (by decide +kernel)
  have h2_22 : Priced ([23] ++ (route ++ strip 1048576 m)) 22 10916218471825456497260844731646290148 :=
    prepend 23 _ h3_22 h3_44 (by decide +kernel)
  have h1_11 : Priced ([19, 23] ++ (route ++ strip 1048576 m)) 11 2972800431695022492773882987766712471 :=
    prepend 19 _ h2_11 h2_22 (by decide +kernel)
  have h3_88 : Priced ([] ++ (route ++ strip 1048576 m)) 88 114403324306957813972138462028035479854 :=
    start m _ _ (by decide) (by decide +kernel)
  have h2_44 : Priced ([23] ++ (route ++ strip 1048576 m)) 44 41577511388592265891968140373256005386 :=
    prepend 23 _ h3_44 h3_88 (by decide +kernel)
  have h1_22 : Priced ([19, 23] ++ (route ++ strip 1048576 m)) 22 14505548696192134143007559781000883628 :=
    prepend 19 _ h2_22 h2_44 (by decide +kernel)
  have h0_11 : Priced ([17, 19, 23] ++ (route ++ strip 1048576 m)) 11 4433862787069781796960022720536226735 :=
    prepend 17 _ h1_11 h1_22 (by decide +kernel)
  have h3_96 : Priced ([] ++ (route ++ strip 1048576 m)) 96 132126857874178199674588861791704533211 :=
    start m _ _ (by decide) (by decide +kernel)
  have h2_48 : Priced ([23] ++ (route ++ strip 1048576 m)) 48 48628258356636647755221652426031041198 :=
    prepend 23 _ h3_48 h3_96 (by decide +kernel)
  have h1_24 : Priced ([19, 23] ++ (route ++ strip 1048576 m)) 24 17291723453923641307690776959994122904 :=
    prepend 19 _ h2_24 h2_48 (by decide +kernel)
  have h0_12 : Priced ([17, 19, 23] ++ (route ++ strip 1048576 m)) 12 5467975084754144284573664117617332886 :=
    prepend 17 _ h1_12 h1_24 (by decide +kernel)
  have h3_13 : Priced ([] ++ (route ++ strip 1048576 m)) 13 2217400133944095252699273374965077848 :=
    start m _ _ (by decide) (by decide +kernel)
  have h3_26 : Priced ([] ++ (route ++ strip 1048576 m)) 26 12580829864824877582693274565854085954 :=
    start m _ _ (by decide) (by decide +kernel)
  have h2_13 : Priced ([23] ++ (route ++ strip 1048576 m)) 13 3238778353407670683875391092076195972 :=
    prepend 23 _ h3_13 h3_26 (by decide +kernel)
  have h3_52 : Priced ([] ++ (route ++ strip 1048576 m)) 52 47656692807046082679520728553231711553 :=
    start m _ _ (by decide) (by decide +kernel)
  have h2_26 : Priced ([23] ++ (route ++ strip 1048576 m)) 26 15820586508484948470741948329817475696 :=
    prepend 23 _ h3_26 h3_52 (by decide +kernel)
  have h1_13 : Priced ([19, 23] ++ (route ++ strip 1048576 m)) 13 4745071288413615129018972418056294413 :=
    prepend 19 _ h2_13 h2_26 (by decide +kernel)
  have h3_104 : Priced ([] ++ (route ++ strip 1048576 m)) 104 151400292948075886906943903922512959446 :=
    start m _ _ (by decide) (by decide +kernel)
  have h2_52 : Priced ([23] ++ (route ++ strip 1048576 m)) 52 56465139874165482928192680045542373194 :=
    prepend 23 _ h3_52 h3_104 (by decide +kernel)
  have h1_26 : Priced ([19, 23] ++ (route ++ strip 1048576 m)) 26 20485552151998835736699696923334775504 :=
    prepend 19 _ h2_26 h2_52 (by decide +kernel)
  have h0_13 : Priced ([17, 19, 23] ++ (route ++ strip 1048576 m)) 13 6723444693712383512992366126829501171 :=
    prepend 17 _ h1_13 h1_26 (by decide +kernel)
  have h3_112 : Priced ([] ++ (route ++ strip 1048576 m)) 112 170838490784112507630751387687165825171 :=
    start m _ _ (by decide) (by decide +kernel)
  have h2_56 : Priced ([23] ++ (route ++ strip 1048576 m)) 56 64337978477206400024457300190832621777 :=
    prepend 23 _ h3_56 h3_112 (by decide +kernel)
  have h1_28 : Priced ([19, 23] ++ (route ++ strip 1048576 m)) 28 23687714648430334251151191838124255859 :=
    prepend 19 _ h2_28 h2_56 (by decide +kernel)
  have h0_14 : Priced ([17, 19, 23] ++ (route ++ strip 1048576 m)) 14 7980859066067688988586259020018794898 :=
    prepend 17 _ h1_14 h1_28 (by decide +kernel)
  have h3_15 : Priced ([] ++ (route ++ strip 1048576 m)) 15 3443921302968930830802992023448591507 :=
    start m _ _ (by decide) (by decide +kernel)
  have h3_30 : Priced ([] ++ (route ++ strip 1048576 m)) 30 17096346904521041530482237341664774219 :=
    start m _ _ (by decide) (by decide +kernel)
  have h2_15 : Priced ([23] ++ (route ++ strip 1048576 m)) 15 4776416926589643224901771159814249314 :=
    prepend 23 _ h3_15 h3_30 (by decide +kernel)
  have h3_60 : Priced ([] ++ (route ++ strip 1048576 m)) 60 61484904938986549815972418351537009166 :=
    start m _ _ (by decide) (by decide +kernel)
  have h2_30 : Priced ([23] ++ (route ++ strip 1048576 m)) 30 21119203259489600841393424459892552746 :=
    prepend 23 _ h3_30 h3_60 (by decide +kernel)
  have h1_15 : Priced ([19, 23] ++ (route ++ strip 1048576 m)) 15 6725862029120409195401129105974118809 :=
    prepend 19 _ h2_15 h2_30 (by decide +kernel)
  have h3_120 : Priced ([] ++ (route ++ strip 1048576 m)) 120 190445141269317871377095534855290487548 :=
    start m _ _ (by decide) (by decide +kernel)
  have h2_60 : Priced ([23] ++ (route ++ strip 1048576 m)) 60 72247271781947215790156131087051919660 :=
    prepend 23 _ h3_60 h3_120 (by decide +kernel)
  have h1_30 : Priced ([19, 23] ++ (route ++ strip 1048576 m)) 30 26898285453524801991298248046597119432 :=
    prepend 19 _ h2_30 h2_60 (by decide +kernel)
  have h0_15 : Priced ([17, 19, 23] ++ (route ++ strip 1048576 m)) 15 9240230647820775261725889017692702195 :=
    prepend 17 _ h1_15 h1_30 (by decide +kernel)
  have h3_128 : Priced ([] ++ (route ++ strip 1048576 m)) 128 210226304762528703431120612222189109456 :=
    start m _ _ (by decide) (by decide +kernel)
  have h2_64 : Priced ([23] ++ (route ++ strip 1048576 m)) 64 80194241272298416171614377899867333411 :=
    prepend 23 _ h3_64 h3_128 (by decide +kernel)
  have h1_32 : Priced ([19, 23] ++ (route ++ strip 1048576 m)) 32 30117549269101647158097885089757084656 :=
    prepend 19 _ h2_32 h2_64 (by decide +kernel)
  have h0_16 : Priced ([17, 19, 23] ++ (route ++ strip 1048576 m)) 16 10501629692840507852491809768055122607 :=
    prepend 17 _ h1_16 h1_32 (by decide +kernel)
  have h3_17 : Priced ([] ++ (route ++ strip 1048576 m)) 17 4676965835455802768765703290370133773 :=
    start m _ _ (by decide) (by decide +kernel)
  have h3_34 : Priced ([] ++ (route ++ strip 1048576 m)) 34 21646468052871672742012295730674178928 :=
    start m _ _ (by decide) (by decide +kernel)
  have h2_17 : Priced ([23] ++ (route ++ strip 1048576 m)) 17 6322230671774383355427267551564489371 :=
    prepend 23 _ h3_17 h3_34 (by decide +kernel)
  have h3_68 : Priced ([] ++ (route ++ strip 1048576 m)) 68 75481600077219146784236209509823487158 :=
    start m _ _ (by decide) (by decide +kernel)
  have h2_34 : Priced ([23] ++ (route ++ strip 1048576 m)) 34 26460299348421524156260761247094726471 :=
    prepend 23 _ h3_34 h3_68 (by decide +kernel)
  have h1_17 : Priced ([19, 23] ++ (route ++ strip 1048576 m)) 17 8717466723824163417029843989682199918 :=
    prepend 19 _ h2_17 h2_34 (by decide +kernel)
  have h3_136 : Priced ([] ++ (route ++ strip 1048576 m)) 136 230322951122645444888206404122222368222 :=
    start m _ _ (by decide) (by decide +kernel)
  have h2_68 : Priced ([23] ++ (route ++ strip 1048576 m)) 68 88236973668126576084469750369376362515 :=
    prepend 23 _ h3_68 h3_136 (by decide +kernel)
  have h1_34 : Priced ([19, 23] ++ (route ++ strip 1048576 m)) 34 33366197373014220458430683487270236936 :=
    prepend 19 _ h2_34 h2_68 (by decide +kernel)
  have h0_17 : Priced ([17, 19, 23] ++ (route ++ strip 1048576 m)) 17 11771527611256668170479913947814536337 :=
    prepend 17 _ h1_17 h1_34 (by decide +kernel)
  have h3_144 : Priced ([] ++ (route ++ strip 1048576 m)) 144 250642039142663891583444664098657555829 :=
    start m _ _ (by decide) (by decide +kernel)
  have h2_72 : Priced ([23] ++ (route ++ strip 1048576 m)) 72 96330783675461388148319133887780872153 :=
    prepend 23 _ h3_72 h3_144 (by decide +kernel)
  have h1_36 : Priced ([19, 23] ++ (route ++ strip 1048576 m)) 36 36627294607619863218848175970774493442 :=
    prepend 19 _ h2_36 h2_72 (by decide +kernel)
  have h0_18 : Priced ([17, 19, 23] ++ (route ++ strip 1048576 m)) 18 13044471399696722950688984798809844975 :=
    prepend 17 _ h1_18 h1_36 (by decide +kernel)
  have h3_19 : Priced ([] ++ (route ++ strip 1048576 m)) 19 5917943026491154730365739476010323415 :=
    start m _ _ (by decide) (by decide +kernel)
  have h3_38 : Priced ([] ++ (route ++ strip 1048576 m)) 38 26238470716239469404749273674778655083 :=
    start m _ _ (by decide) (by decide +kernel)
  have h2_19 : Priced ([23] ++ (route ++ strip 1048576 m)) 19 7877974067064585005329476781820225278 :=
    prepend 23 _ h3_19 h3_38 (by decide +kernel)
  have h3_76 : Priced ([] ++ (route ++ strip 1048576 m)) 76 89680790271650870346786569078830679738 :=
    start m _ _ (by decide) (by decide +kernel)
  have h2_38 : Priced ([23] ++ (route ++ strip 1048576 m)) 38 31852724807734257695457349875017009475 :=
    prepend 23 _ h3_38 h3_76 (by decide +kernel)
  have h1_19 : Priced ([19, 23] ++ (route ++ strip 1048576 m)) 19 10722185662500713673800851635143054832 :=
    prepend 19 _ h2_19 h2_38 (by decide +kernel)
  have h3_152 : Priced ([] ++ (route ++ strip 1048576 m)) 152 271183831063864553580167893970064760551 :=
    start m _ _ (by decide) (by decide +kernel)
  have h2_76 : Priced ([23] ++ (route ++ strip 1048576 m)) 76 104475086788839910536985470543020919786 :=
    prepend 23 _ h3_76 h3_152 (by decide +kernel)
  have h1_38 : Priced ([19, 23] ++ (route ++ strip 1048576 m)) 38 39900598806280846375574897618709617961 :=
    prepend 19 _ h2_38 h2_76 (by decide +kernel)
  have h0_19 : Priced ([17, 19, 23] ++ (route ++ strip 1048576 m)) 19 14320386757815724732282022133773601760 :=
    prepend 17 _ h1_19 h1_38 (by decide +kernel)
  have h3_160 : Priced ([] ++ (route ++ strip 1048576 m)) 160 291952781077449376786775252029184418971 :=
    start m _ _ (by decide) (by decide +kernel)
  have h2_80 : Priced ([23] ++ (route ++ strip 1048576 m)) 80 112670569947201546456098855627884736823 :=
    prepend 23 _ h3_80 h3_160 (by decide +kernel)
  have h1_40 : Priced ([19, 23] ++ (route ++ strip 1048576 m)) 40 43186234990974589944533479505197927586 :=
    prepend 19 _ h2_40 h2_80 (by decide +kernel)
  have h0_20 : Priced ([17, 19, 23] ++ (route ++ strip 1048576 m)) 20 15599299969905932441552156946696053874 :=
    prepend 17 _ h1_20 h1_40 (by decide +kernel)
  have h3_21 : Priced ([] ++ (route ++ strip 1048576 m)) 21 7485935489055086047444191191481103316 :=
    start m _ _ (by decide) (by decide +kernel)
  have h3_42 : Priced ([] ++ (route ++ strip 1048576 m)) 42 31594531082062924169624835461540295186 :=
    start m _ _ (by decide) (by decide +kernel)
  have h2_21 : Priced ([23] ++ (route ++ strip 1048576 m)) 21 9786441112173194172278346736778702838 :=
    prepend 23 _ h3_21 h3_42 (by decide +kernel)
  have h3_84 : Priced ([] ++ (route ++ strip 1048576 m)) 84 105601876594678780970247062106471136777 :=
    start m _ _ (by decide) (by decide +kernel)
  have h2_42 : Priced ([23] ++ (route ++ strip 1048576 m)) 42 38065551406334445157896731146536227045 :=
    prepend 23 _ h3_42 h3_84 (by decide +kernel)
  have h1_21 : Priced ([19, 23] ++ (route ++ strip 1048576 m)) 21 13115603442493290401941299383683127777 :=
    prepend 19 _ h2_21 h2_42 (by decide +kernel)
  have h3_168 : Priced ([] ++ (route ++ strip 1048576 m)) 168 316075213676220937704381068980930076237 :=
    start m _ _ (by decide) (by decide +kernel)
  have h2_84 : Priced ([23] ++ (route ++ strip 1048576 m)) 84 122570896423004790189902003687321662628 :=
    prepend 23 _ h3_84 h3_168 (by decide +kernel)
  have h1_42 : Priced ([19, 23] ++ (route ++ strip 1048576 m)) 42 47335193330693702468050982880442799013 :=
    prepend 19 _ h2_42 h2_84 (by decide +kernel)
  have h0_21 : Priced ([17, 19, 23] ++ (route ++ strip 1048576 m)) 21 17300569266509991407450439675079767047 :=
    prepend 17 _ h1_21 h1_42 (by decide +kernel)
  have h3_176 : Priced ([] ++ (route ++ strip 1048576 m)) 176 340429791384496987637664634358762256752 :=
    start m _ _ (by decide) (by decide +kernel)
  have h2_88 : Priced ([23] ++ (route ++ strip 1048576 m)) 88 132522528252695412423051766282784113790 :=
    prepend 23 _ h3_88 h3_176 (by decide +kernel)
  have h1_44 : Priced ([19, 23] ++ (route ++ strip 1048576 m)) 44 51496358839677123317436111597065859879 :=
    prepend 19 _ h2_44 h2_88 (by decide +kernel)
  have h0_22 : Priced ([17, 19, 23] ++ (route ++ strip 1048576 m)) 22 19004782874815883240876605765672964983 :=
    prepend 17 _ h1_22 h1_44 (by decide +kernel)
  have h3_23 : Priced ([] ++ (route ++ strip 1048576 m)) 23 9380848698034829742777141793547859744 :=
    start m _ _ (by decide) (by decide +kernel)
  have h3_46 : Priced ([] ++ (route ++ strip 1048576 m)) 46 37714246884290689535190108558249108995 :=
    start m _ _ (by decide) (by decide +kernel)
  have h2_23 : Priced ([23] ++ (route ++ strip 1048576 m)) 23 12047519179579292083507316309118521465 :=
    prepend 23 _ h3_23 h3_46 (by decide +kernel)
  have h3_92 : Priced ([] ++ (route ++ strip 1048576 m)) 92 123244878806946837888176834546483650132 :=
    start m _ _ (by decide) (by decide +kernel)
  have h2_46 : Priced ([23] ++ (route ++ strip 1048576 m)) 46 45098401703270462967718739498733493768 :=
    prepend 23 _ h3_46 h3_92 (by decide +kernel)
  have h1_23 : Priced ([19, 23] ++ (route ++ strip 1048576 m)) 23 15897587066017074459215887323704288566 :=
    prepend 19 _ h2_23 h2_46 (by decide +kernel)
  have h3_184 : Priced ([] ++ (route ++ strip 1048576 m)) 184 365019640502752729262163901121371296470 :=
    start m _ _ (by decide) (by decide +kernel)
  have h2_92 : Priced ([23] ++ (route ++ strip 1048576 m)) 92 142525747141994243263117250227359394035 :=
    prepend 23 _ h3_92 h3_184 (by decide +kernel)
  have h1_46 : Priced ([19, 23] ++ (route ++ strip 1048576 m)) 46 55669735967787676836595548016320101481 :=
    prepend 19 _ h2_46 h2_92 (by decide +kernel)
  have h0_23 : Priced ([17, 19, 23] ++ (route ++ strip 1048576 m)) 23 20711932807831291323997525714755606309 :=
    prepend 17 _ h1_23 h1_46 (by decide +kernel)
  have h3_192 : Priced ([] ++ (route ++ strip 1048576 m)) 192 389848835322186817300834167829370687397 :=
    start m _ _ (by decide) (by decide +kernel)
  have h2_96 : Priced ([23] ++ (route ++ strip 1048576 m)) 96 152581091841708118358485644499802542281 :=
    prepend 23 _ h3_96 h3_192 (by decide +kernel)
  have h1_48 : Priced ([19, 23] ++ (route ++ strip 1048576 m)) 48 59855399393949837801626574893244233589 :=
    prepend 19 _ h2_48 h2_96 (by decide +kernel)
  have h0_24 : Priced ([17, 19, 23] ++ (route ++ strip 1048576 m)) 24 22422029782259157682185426787764965462 :=
    prepend 17 _ h1_24 h1_48 (by decide +kernel)
  have h3_25 : Priced ([] ++ (route ++ strip 1048576 m)) 25 11454884126870264905296332886326553536 :=
    start m _ _ (by decide) (by decide +kernel)
  have h3_50 : Priced ([] ++ (route ++ strip 1048576 m)) 50 44217228205387051914435116612780661256 :=
    start m _ _ (by decide) (by decide +kernel)
  have h2_25 : Priced ([23] ++ (route ++ strip 1048576 m)) 25 14499727896194781788186849576117971638 :=
    prepend 23 _ h3_25 h3_50 (by decide +kernel)
  have h3_100 : Priced ([] ++ (route ++ strip 1048576 m)) 100 141743440267301534796717550693338812071 :=
    start m _ _ (by decide) (by decide +kernel)
  have h2_50 : Priced ([23] ++ (route ++ strip 1048576 m)) 50 52542299503146727378098789205754670128 :=
    prepend 23 _ h3_50 h3_100 (by decide +kernel)
  have h1_25 : Priced ([19, 23] ++ (route ++ strip 1048576 m)) 25 18887618019806469910487768009166948445 :=
    prepend 19 _ h2_25 h2_50 (by decide +kernel)
  have h3_200 : Priced ([] ++ (route ++ strip 1048576 m)) 200 416188284426005922014225802898353362171 :=
    start m _ _ (by decide) (by decide +kernel)
  have h2_100 : Priced ([23] ++ (route ++ strip 1048576 m)) 100 163416666394284145809512153764222020901 :=
    prepend 23 _ h3_100 h3_200 (by decide +kernel)
  have h1_50 : Priced ([19, 23] ++ (route ++ strip 1048576 m)) 50 64455712340926528795899817248713697111 :=
    prepend 19 _ h2_50 h2_100 (by decide +kernel)
  have h0_25 : Priced ([17, 19, 23] ++ (route ++ strip 1048576 m)) 25 24351625879899808150938772112462510834 :=
    prepend 17 _ h1_25 h1_50 (by decide +kernel)
  have h3_208 : Priced ([] ++ (route ++ strip 1048576 m)) 208 442772798296955144540597327615071083042 :=
    start m _ _ (by decide) (by decide +kernel)
  have h2_104 : Priced ([23] ++ (route ++ strip 1048576 m)) 104 174304557968598196179511752375016378482 :=
    prepend 23 _ h3_104 h3_208 (by decide +kernel)
  have h1_52 : Priced ([19, 23] ++ (route ++ strip 1048576 m)) 52 69068172035275691639832608686271142832 :=
    prepend 19 _ h2_52 h2_104 (by decide +kernel)
  have h0_26 : Priced ([17, 19, 23] ++ (route ++ strip 1048576 m)) 26 26284103808938573728627439570246139448 :=
    prepend 17 _ h1_26 h1_52 (by decide +kernel)
  have h3_27 : Priced ([] ++ (route ++ strip 1048576 m)) 27 13707955335237184076534029195664575398 :=
    start m _ _ (by decide) (by decide +kernel)
  have h3_54 : Priced ([] ++ (route ++ strip 1048576 m)) 54 51103200228158400749187655397418417783 :=
    start m _ _ (by decide) (by decide +kernel)
  have h2_27 : Priced ([23] ++ (route ++ strip 1048576 m)) 27 17142969740703137998454830736944213186 :=
    prepend 23 _ h3_27 h3_54 (by decide +kernel)
  have h3_108 : Priced ([] ++ (route ++ strip 1048576 m)) 108 161098616618668788625582956024854941218 :=
    start m _ _ (by decide) (by decide +kernel)
  have h2_54 : Priced ([23] ++ (route ++ strip 1048576 m)) 54 60397048251129600036034437787267625044 :=
    prepend 23 _ h3_54 h3_108 (by decide +kernel)
  have h1_27 : Priced ([19, 23] ++ (route ++ strip 1048576 m)) 27 22085591164582096616730185125430629483 :=
    prepend 19 _ h2_27 h2_54 (by decide +kernel)
  have h3_216 : Priced ([] ++ (route ++ strip 1048576 m)) 216 469609982423102643303588262165322793588 :=
    start m _ _ (by decide) (by decide +kernel)
  have h2_108 : Priced ([23] ++ (route ++ strip 1048576 m)) 108 185246344018929603606642091680176579593 :=
    prepend 23 _ h3_108 h3_216 (by decide +kernel)
  have h1_54 : Priced ([19, 23] ++ (route ++ strip 1048576 m)) 54 73693147925575754156850411163645236933 :=
    prepend 19 _ h2_54 h2_108 (by decide +kernel)
  have h0_27 : Priced ([17, 19, 23] ++ (route ++ strip 1048576 m)) 27 28219554227998234745073537295281846771 :=
    prepend 17 _ h1_27 h1_54 (by decide +kernel)
  have h3_224 : Priced ([] ++ (route ++ strip 1048576 m)) 224 496703395738205272773697954447103100511 :=
    start m _ _ (by decide) (by decide +kernel)
  have h2_112 : Priced ([23] ++ (route ++ strip 1048576 m)) 112 196242308722588552639160009261279782544 :=
    prepend 23 _ h3_112 h3_224 (by decide +kernel)
  have h1_56 : Priced ([19, 23] ++ (route ++ strip 1048576 m)) 56 78330619265312719456357508580867018760 :=
    prepend 19 _ h2_56 h2_112 (by decide +kernel)
  have h0_28 : Priced ([17, 19, 23] ++ (route ++ strip 1048576 m)) 28 30157956699837199684918384900019486101 :=
    prepend 17 _ h1_28 h1_56 (by decide +kernel)
  have h3_29 : Priced ([] ++ (route ++ strip 1048576 m)) 29 15965714778666303108325415089649928181 :=
    start m _ _ (by decide) (by decide +kernel)
  have h3_58 : Priced ([] ++ (route ++ strip 1048576 m)) 58 58017287401516714380294092199585382614 :=
    start m _ _ (by decide) (by decide +kernel)
  have h2_29 : Priced ([23] ++ (route ++ strip 1048576 m)) 29 19792277874128092006676513743175543148 :=
    prepend 23 _ h3_29 h3_58 (by decide +kernel)
  have h3_116 : Priced ([] ++ (route ++ strip 1048576 m)) 116 180620656444750939467205811138453264294 :=
    start m _ _ (by decide) (by decide +kernel)
  have h2_58 : Priced ([23] ++ (route ++ strip 1048576 m)) 58 68288073815824609973641840372459963890 :=
    prepend 23 _ h3_58 h3_116 (by decide +kernel)
  have h1_29 : Priced ([19, 23] ++ (route ++ strip 1048576 m)) 29 25291954485027824157981538868505113975 :=
    prepend 19 _ h2_29 h2_58 (by decide +kernel)
  have h3_232 : Priced ([] ++ (route ++ strip 1048576 m)) 232 524058911464939934692499848012616373993 :=
    start m _ _ (by decide) (by decide +kernel)
  have h2_116 : Priced ([23] ++ (route ++ strip 1048576 m)) 116 207293494975350292127517225072227564865 :=
    prepend 23 _ h3_116 h3_232 (by decide +kernel)
  have h1_58 : Priced ([19, 23] ++ (route ++ strip 1048576 m)) 58 82980798520403508600863023810903625504 :=
    prepend 19 _ h2_58 h2_116 (by decide +kernel)
  have h0_29 : Priced ([17, 19, 23] ++ (route ++ strip 1048576 m)) 29 32099358154642464528221662613704989936 :=
    prepend 17 _ h1_29 h1_58 (by decide +kernel)
  have h3_240 : Priced ([] ++ (route ++ strip 1048576 m)) 240 551679942868824344263892279403354698750 :=
    start m _ _ (by decide) (by decide +kernel)
  have h2_120 : Priced ([23] ++ (route ++ strip 1048576 m)) 120 218400129598700605076318872769882499972 :=
    prepend 23 _ h3_120 h3_240 (by decide +kernel)
  have h1_60 : Priced ([19, 23] ++ (route ++ strip 1048576 m)) 60 87643645460159014966014803524192733531 :=
    prepend 19 _ h2_60 h2_120 (by decide +kernel)
  have h0_30 : Priced ([17, 19, 23] ++ (route ++ strip 1048576 m)) 30 34043732120744319739191294336396753941 :=
    prepend 17 _ h1_30 h1_60 (by decide +kernel)
  have h3_31 : Priced ([] ++ (route ++ strip 1048576 m)) 31 18228140028588038008221400719428323458 :=
    start m _ _ (by decide) (by decide +kernel)
  have h3_62 : Priced ([] ++ (route ++ strip 1048576 m)) 62 64959570863154790338910180027134930864 :=
    start m _ _ (by decide) (by decide +kernel)
  have h2_31 : Priced ([23] ++ (route ++ strip 1048576 m)) 31 22447635960033141086497211266940476835 :=
    prepend 23 _ h3_31 h3_62 (by decide +kernel)
  have h3_124 : Priced ([] ++ (route ++ strip 1048576 m)) 124 200312355277372477738055244012354033115 :=
    start m _ _ (by decide) (by decide +kernel)
  have h2_62 : Priced ([23] ++ (route ++ strip 1048576 m)) 62 76215617005167595480036360261559583938 :=
    prepend 23 _ h3_62 h3_124 (by decide +kernel)
  have h1_31 : Priced ([19, 23] ++ (route ++ strip 1048576 m)) 31 28506711425043483732154068881911177382 :=
    prepend 19 _ h2_31 h2_62 (by decide +kernel)
  have h3_248 : Priced ([] ++ (route ++ strip 1048576 m)) 248 579571286633840663491042485884109210906 :=
    start m _ _ (by decide) (by decide +kernel)
  have h2_124 : Priced ([23] ++ (route ++ strip 1048576 m)) 124 229562880651282371017642728828339631809 :=
    prepend 23 _ h3_124 h3_248 (by decide +kernel)
  have h1_62 : Priced ([19, 23] ++ (route ++ strip 1048576 m)) 62 92319252670253347444467619382081126082 :=
    prepend 19 _ h2_62 h2_124 (by decide +kernel)
  have h0_31 : Priced ([17, 19, 23] ++ (route ++ strip 1048576 m)) 31 35991089862144305708180198090258673107 :=
    prepend 17 _ h1_31 h1_62 (by decide +kernel)
  have h3_256 : Priced ([] ++ (route ++ strip 1048576 m)) 256 607749335814139804009245312862652430429 :=
    start m _ _ (by decide) (by decide +kernel)
  have h2_128 : Priced ([23] ++ (route ++ strip 1048576 m)) 128 240786483059682297582775006377510481278 :=
    prepend 23 _ h3_128 h3_256 (by decide +kernel)
  have h1_64 : Priced ([19, 23] ++ (route ++ strip 1048576 m)) 64 97009029102097176280165195475070652478 :=
    prepend 19 _ h2_64 h2_128 (by decide +kernel)
  have h0_32 : Priced ([17, 19, 23] ++ (route ++ strip 1048576 m)) 32 37941839255184607918270160955199881975 :=
    prepend 17 _ h1_32 h1_64 (by decide +kernel)
  have h3_33 : Priced ([] ++ (route ++ strip 1048576 m)) 33 20502956755538676706986562728727151358 :=
    start m _ _ (by decide) (by decide +kernel)
  have h3_66 : Priced ([] ++ (route ++ strip 1048576 m)) 66 71956812464049561903192970334275957355 :=
    start m _ _ (by decide) (by decide +kernel)
  have h2_33 : Priced ([23] ++ (route ++ strip 1048576 m)) 33 25117889444274611130292821999641787005 :=
    prepend 23 _ h3_33 h3_66 (by decide +kernel)
  have h3_132 : Priced ([] ++ (route ++ strip 1048576 m)) 132 220246764226125850613342422993875244206 :=
    start m _ _ (by decide) (by decide +kernel)
  have h2_66 : Priced ([23] ++ (route ++ strip 1048576 m)) 66 84209162567701108297907644020134738935 :=
    prepend 23 _ h3_66 h3_132 (by decide +kernel)
  have h1_33 : Priced ([19, 23] ++ (route ++ strip 1048576 m)) 33 31740295069153572450878577539679706385 :=
    prepend 19 _ h2_33 h2_66 (by decide +kernel)
  have h3_264 : Priced ([] ++ (route ++ strip 1048576 m)) 264 636334271257307650790948756316424797643 :=
    start m _ _ (by decide) (by decide +kernel)
  have h2_132 : Priced ([23] ++ (route ++ strip 1048576 m)) 132 252134264639724780035554560248142864997 :=
    prepend 23 _ h3_132 h3_264 (by decide +kernel)
  have h1_66 : Priced ([19, 23] ++ (route ++ strip 1048576 m)) 66 101741862727087544585418945268443056325 :=
    prepend 19 _ h2_66 h2_132 (by decide +kernel)
  have h0_33 : Priced ([17, 19, 23] ++ (route ++ strip 1048576 m)) 33 39907092373981403462090274850409985547 :=
    prepend 17 _ h1_33 h1_66 (by decide +kernel)
  have h3_272 : Priced ([] ++ (route ++ strip 1048576 m)) 272 665240963036629396513534375375029797422 :=
    start m _ _ (by decide) (by decide +kernel)
  have h2_136 : Priced ([23] ++ (route ++ strip 1048576 m)) 136 263553422411703324395578637725328687587 :=
    prepend 23 _ h3_136 h3_272 (by decide +kernel)
  have h1_68 : Priced ([19, 23] ++ (route ++ strip 1048576 m)) 68 106492085109940172108401203242911156752 :=
    prepend 19 _ h2_68 h2_136 (by decide +kernel)
  have h0_34 : Priced ([17, 19, 23] ++ (route ++ strip 1048576 m)) 34 41876688017758049762594893466906980254 :=
    prepend 17 _ h1_34 h1_68 (by decide +kernel)
  have h3_35 : Priced ([] ++ (route ++ strip 1048576 m)) 35 22791806546598646573703783881185953295 :=
    start m _ _ (by decide) (by decide +kernel)
  have h3_70 : Priced ([] ++ (route ++ strip 1048576 m)) 70 79016508861105199945203290538823623766 :=
    start m _ _ (by decide) (by decide +kernel)
  have h2_35 : Priced ([23] ++ (route ++ strip 1048576 m)) 35 27805024329804914419086107802223463323 :=
    prepend 23 _ h3_35 h3_70 (by decide +kernel)
  have h3_140 : Priced ([] ++ (route ++ strip 1048576 m)) 140 240454870733922798029985531752371374512 :=
    start m _ _ (by decide) (by decide +kernel)
  have h2_70 : Priced ([23] ++ (route ++ strip 1048576 m)) 70 92277588971270941009014010610208785575 :=
    prepend 23 _ h3_70 h3_140 (by decide +kernel)
  have h1_35 : Priced ([19, 23] ++ (route ++ strip 1048576 m)) 35 34995221609917685695234408018222334266 :=
    prepend 19 _ h2_35 h2_70 (by decide +kernel)
  have h3_280 : Priced ([] ++ (route ++ strip 1048576 m)) 280 694473122921463344340064151185574462270 :=
    start m _ _ (by decide) (by decide +kernel)
  have h2_140 : Priced ([23] ++ (route ++ strip 1048576 m)) 140 275044179686131065459990156424912732616 :=
    prepend 23 _ h3_140 h3_280 (by decide +kernel)
  have h1_70 : Priced ([19, 23] ++ (route ++ strip 1048576 m)) 70 111259634410875565966781406442109089194 :=
    prepend 19 _ h2_70 h2_140 (by decide +kernel)
  have h0_35 : Priced ([17, 19, 23] ++ (route ++ strip 1048576 m)) 35 43850589343330842384529991220212897177 :=
    prepend 17 _ h1_35 h1_70 (by decide +kernel)
  have h3_288 : Priced ([] ++ (route ++ strip 1048576 m)) 288 724032688190117257839452964965323919036 :=
    start m _ _ (by decide) (by decide +kernel)
  have h2_144 : Priced ([23] ++ (route ++ strip 1048576 m)) 144 286606194968984677833798093561402636018 :=
    prepend 23 _ h3_144 h3_288 (by decide +kernel)
  have h1_72 : Priced ([19, 23] ++ (route ++ strip 1048576 m)) 72 116044276851886256585663669247290238605 :=
    prepend 19 _ h2_72 h2_144 (by decide +kernel)
  have h0_36 : Priced ([17, 19, 23] ++ (route ++ strip 1048576 m)) 36 45828709794642062666082800410484138873 :=
    prepend 17 _ h1_36 h1_72 (by decide +kernel)
  have h3_37 : Priced ([] ++ (route ++ strip 1048576 m)) 37 25087828877551236420850783670905856537 :=
    start m _ _ (by decide) (by decide +kernel)
  have h3_74 : Priced ([] ++ (route ++ strip 1048576 m)) 74 86116164847611796887424205072230635729 :=
    start m _ _ (by decide) (by decide +kernel)
  have h2_37 : Priced ([23] ++ (route ++ strip 1048576 m)) 37 30501260405201857624766867282748490608 :=
    prepend 23 _ h3_37 h3_74 (by decide +kernel)
  have h3_148 : Priced ([] ++ (route ++ strip 1048576 m)) 148 260885164747986019451796082736554336397 :=
    start m _ _ (by decide) (by decide +kernel)
  have h2_74 : Priced ([23] ++ (route ++ strip 1048576 m)) 74 100396694253516162920622550817190853416 :=
    prepend 23 _ h3_74 h3_148 (by decide +kernel)
  have h1_37 : Priced ([19, 23] ++ (route ++ strip 1048576 m)) 37 38262447624302958032140381400782518517 :=
    prepend 19 _ h2_37 h2_74 (by decide +kernel)
  have h3_296 : Priced ([] ++ (route ++ strip 1048576 m)) 296 753925458725409651297591030711906688806 :=
    start m _ _ (by decide) (by decide +kernel)
  have h2_148 : Priced ([23] ++ (route ++ strip 1048576 m)) 148 298240476158422703678019314970398592422 :=
    prepend 23 _ h3_148 h3_296 (by decide +kernel)
  have h1_74 : Priced ([19, 23] ++ (route ++ strip 1048576 m)) 74 120846215938508973748114609598206833340 :=
    prepend 19 _ h2_74 h2_148 (by decide +kernel)
  have h0_37 : Priced ([17, 19, 23] ++ (route ++ strip 1048576 m)) 37 47811094983820126008471567083901211419 :=
    prepend 17 _ h1_37 h1_74 (by decide +kernel)
  have h3_304 : Priced ([] ++ (route ++ strip 1048576 m)) 304 784154131744438881628361032825384670596 :=
    start m _ _ (by decide) (by decide +kernel)
  have h2_152 : Priced ([23] ++ (route ++ strip 1048576 m)) 152 309946789927427749347708666843907108201 :=
    prepend 23 _ h3_152 h3_304 (by decide +kernel)
  have h1_76 : Priced ([19, 23] ++ (route ++ strip 1048576 m)) 76 125665217799500513522425716412319857357 :=
    prepend 19 _ h2_76 h2_152 (by decide +kernel)
  have h0_38 : Priced ([17, 19, 23] ++ (route ++ strip 1048576 m)) 38 49797650389049151971145799184843804578 :=
    prepend 17 _ h1_38 h1_76 (by decide +kernel)
  have h3_39 : Priced ([] ++ (route ++ strip 1048576 m)) 39 27390942129134017026797274016799060288 :=
    start m _ _ (by decide) (by decide +kernel)
  have h3_78 : Priced ([] ++ (route ++ strip 1048576 m)) 78 93255644042255764058081468656952890884 :=
    start m _ _ (by decide) (by decide +kernel)
  have h2_39 : Priced ([23] ++ (route ++ strip 1048576 m)) 39 33206512829905884499225756054455167971 :=
    prepend 23 _ h3_39 h3_78 (by decide +kernel)
  have h3_156 : Priced ([] ++ (route ++ strip 1048576 m)) 156 281539971402456636476373367548915681947 :=
    start m _ _ (by decide) (by decide +kernel)
  have h2_78 : Priced ([23] ++ (route ++ strip 1048576 m)) 78 108566486828149933023863345062362466829 :=
    prepend 23 _ h3_78 h3_156 (by decide +kernel)
  have h1_39 : Priced ([19, 23] ++ (route ++ strip 1048576 m)) 39 41541895445155426693428647516601883268 :=
    prepend 19 _ h2_39 h2_78 (by decide +kernel)
  have h3_312 : Priced ([] ++ (route ++ strip 1048576 m)) 312 814728121379979984859007577463367815123 :=
    start m _ _ (by decide) (by decide +kernel)
  have h2_156 : Priced ([23] ++ (route ++ strip 1048576 m)) 156 321727509636428598145940085779177572134 :=
    prepend 23 _ h3_156 h3_312 (by decide +kernel)
  have h1_78 : Priced ([19, 23] ++ (route ++ strip 1048576 m)) 78 130501950121094445725561555886732859545 :=
    prepend 19 _ h2_78 h2_156 (by decide +kernel)
  have h0_39 : Priced ([17, 19, 23] ++ (route ++ strip 1048576 m)) 39 51788566668150344946106389880779464625 :=
    prepend 17 _ h1_39 h1_78 (by decide +kernel)
  have h3_320 : Priced ([] ++ (route ++ strip 1048576 m)) 320 845648376630186827065385535715045520998 :=
    start m _ _ (by decide) (by decide +kernel)
  have h2_160 : Priced ([23] ++ (route ++ strip 1048576 m)) 160 333581933757022167979634680481293895561 :=
    prepend 23 _ h3_160 h3_320 (by decide +kernel)
  have h1_80 : Priced ([19, 23] ++ (route ++ strip 1048576 m)) 80 135356059471033901957909303693531595188 :=
    prepend 19 _ h2_80 h2_160 (by decide +kernel)
  have h0_40 : Priced ([17, 19, 23] ++ (route ++ strip 1048576 m)) 40 53783720364312865945648131520892399887 :=
    prepend 17 _ h1_40 h1_80 (by decide +kernel)
  by_cases eq : c = 0
  · subst c; exact h0_0
  by_cases eq : c = 1
  · subst c; exact h0_1
  by_cases eq : c = 2
  · subst c; exact h0_2
  by_cases eq : c = 3
  · subst c; exact h0_3
  by_cases eq : c = 4
  · subst c; exact h0_4
  by_cases eq : c = 5
  · subst c; exact h0_5
  by_cases eq : c = 6
  · subst c; exact h0_6
  by_cases eq : c = 7
  · subst c; exact h0_7
  by_cases eq : c = 8
  · subst c; exact h0_8
  by_cases eq : c = 9
  · subst c; exact h0_9
  by_cases eq : c = 10
  · subst c; exact h0_10
  by_cases eq : c = 11
  · subst c; exact h0_11
  by_cases eq : c = 12
  · subst c; exact h0_12
  by_cases eq : c = 13
  · subst c; exact h0_13
  by_cases eq : c = 14
  · subst c; exact h0_14
  by_cases eq : c = 15
  · subst c; exact h0_15
  by_cases eq : c = 16
  · subst c; exact h0_16
  by_cases eq : c = 17
  · subst c; exact h0_17
  by_cases eq : c = 18
  · subst c; exact h0_18
  by_cases eq : c = 19
  · subst c; exact h0_19
  by_cases eq : c = 20
  · subst c; exact h0_20
  by_cases eq : c = 21
  · subst c; exact h0_21
  by_cases eq : c = 22
  · subst c; exact h0_22
  by_cases eq : c = 23
  · subst c; exact h0_23
  by_cases eq : c = 24
  · subst c; exact h0_24
  by_cases eq : c = 25
  · subst c; exact h0_25
  by_cases eq : c = 26
  · subst c; exact h0_26
  by_cases eq : c = 27
  · subst c; exact h0_27
  by_cases eq : c = 28
  · subst c; exact h0_28
  by_cases eq : c = 29
  · subst c; exact h0_29
  by_cases eq : c = 30
  · subst c; exact h0_30
  by_cases eq : c = 31
  · subst c; exact h0_31
  by_cases eq : c = 32
  · subst c; exact h0_32
  by_cases eq : c = 33
  · subst c; exact h0_33
  by_cases eq : c = 34
  · subst c; exact h0_34
  by_cases eq : c = 35
  · subst c; exact h0_35
  by_cases eq : c = 36
  · subst c; exact h0_36
  by_cases eq : c = 37
  · subst c; exact h0_37
  by_cases eq : c = 38
  · subst c; exact h0_38
  by_cases eq : c = 39
  · subst c; exact h0_39
  by_cases eq : c = 40
  · subst c; exact h0_40
  omega

end NDCSGeneral.Q3.Next
