import NDCSGeneral.Q3.LawColumn0
import NDCSGeneral.Q3.LawColumn1
import NDCSGeneral.Q3.LawColumn2
import NDCSGeneral.Q3.LawColumn3
import NDCSGeneral.Q3.LawColumn4
import NDCSGeneral.Q3.LawColumn5
import NDCSGeneral.Q3.LawColumn6
import NDCSGeneral.Q3.LawColumn7
import NDCSGeneral.Q3.LawColumn8
import NDCSGeneral.Q3.LawColumn9
import NDCSGeneral.Q3.LawColumn10
import NDCSGeneral.Q3.LawColumn11
import NDCSGeneral.Q3.LawColumn12
import NDCSGeneral.Q3.LawColumn13
import NDCSGeneral.Q3.LawColumn14
import NDCSGeneral.Q3.LawColumn15
import NDCSGeneral.Q3.LawColumn16
import NDCSGeneral.Q3.LawColumn17
import NDCSGeneral.Q3.LawColumn18
import NDCSGeneral.Q3.LawColumn19
import NDCSGeneral.Q3.LawColumn20
import NDCSGeneral.Q3.LawColumn21
import NDCSGeneral.Q3.LawColumn22
import NDCSGeneral.Q3.LawColumn23
import NDCSGeneral.Q3.LawColumn24
import NDCSGeneral.Q3.LawColumn25
import NDCSGeneral.Q3.LawColumn26
import NDCSGeneral.Q3.LawColumn27
import NDCSGeneral.Q3.LawColumn28
import NDCSGeneral.Q3.LawColumn29
import NDCSGeneral.Q3.LawColumn30
import NDCSGeneral.Q3.LawColumn31
import NDCSGeneral.Q3.LawColumn32
import NDCSGeneral.Q3.LawColumn33
import NDCSGeneral.Q3.LawColumn34
import NDCSGeneral.Q3.LawColumn35
import NDCSGeneral.Q3.LawColumn36
import NDCSGeneral.Q3.LawColumn37
import NDCSGeneral.Q3.LawColumn38
import NDCSGeneral.Q3.LawColumn39
import NDCSGeneral.Q3.LawColumn40

namespace NDCSGeneral.Q3.Eleven
open DP Sieve Three Grid Twenty Pure Tail After Next
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

def packed (k : Nat) := pack basis (fun i => quoteAt i k)
def replace (k z : Nat) (f : ShapeFn) : ShapeFn := fun i => if i = k then z else f i
theorem retain {k z : Nat} {f : ShapeFn}
    (ok : pack basis (fun i => quoteAt i k) = z) (eq : f = packed) :
    replace k z f = packed := by
  subst f
  funext i
  unfold replace
  split
  · next h => subst i; exact ok.symm
  rfl
def layer0 := replace 0 lane0 (replace 1 lane1 (replace 2 lane2 (replace 3 lane3 (replace 4 lane4 (replace 5 lane5 (replace 6 lane6 (replace 7 lane7 (packed))))))))
theorem layer_eq0 : layer0 = packed :=
  retain column0 (retain column1 (retain column2 (retain column3 (retain column4 (retain column5 (retain column6 (retain column7 (rfl))))))))
def layer1 := replace 8 lane8 (replace 9 lane9 (replace 10 lane10 (replace 11 lane11 (replace 12 lane12 (replace 13 lane13 (replace 14 lane14 (replace 15 lane15 (layer0))))))))
theorem layer_eq1 : layer1 = packed :=
  retain column8 (retain column9 (retain column10 (retain column11 (retain column12 (retain column13 (retain column14 (retain column15 (layer_eq0))))))))
def layer2 := replace 16 lane16 (replace 17 lane17 (replace 18 lane18 (replace 19 lane19 (replace 20 lane20 (replace 21 lane21 (replace 22 lane22 (replace 23 lane23 (layer1))))))))
theorem layer_eq2 : layer2 = packed :=
  retain column16 (retain column17 (retain column18 (retain column19 (retain column20 (retain column21 (retain column22 (retain column23 (layer_eq1))))))))
def layer3 := replace 24 lane24 (replace 25 lane25 (replace 26 lane26 (replace 27 lane27 (replace 28 lane28 (replace 29 lane29 (replace 30 lane30 (replace 31 lane31 (layer2))))))))
theorem layer_eq3 : layer3 = packed :=
  retain column24 (retain column25 (retain column26 (retain column27 (retain column28 (retain column29 (retain column30 (retain column31 (layer_eq2))))))))
def layer4 := replace 32 lane32 (replace 33 lane33 (replace 34 lane34 (replace 35 lane35 (replace 36 lane36 (replace 37 lane37 (replace 38 lane38 (replace 39 lane39 (layer3))))))))
theorem layer_eq4 : layer4 = packed :=
  retain column32 (retain column33 (retain column34 (retain column35 (retain column36 (retain column37 (retain column38 (retain column39 (layer_eq3))))))))
def layer5 := replace 40 lane40 (replace 41 lane41 (replace 42 lane42 (replace 43 lane43 (replace 44 lane44 (replace 45 lane45 (replace 46 lane46 (replace 47 lane47 (layer4))))))))
theorem layer_eq5 : layer5 = packed :=
  retain column40 (retain column41 (retain column42 (retain column43 (retain column44 (retain column45 (retain column46 (retain column47 (layer_eq4))))))))
def layer6 := replace 48 lane48 (replace 49 lane49 (replace 50 lane50 (replace 51 lane51 (replace 52 lane52 (replace 53 lane53 (replace 54 lane54 (replace 55 lane55 (layer5))))))))
theorem layer_eq6 : layer6 = packed :=
  retain column48 (retain column49 (retain column50 (retain column51 (retain column52 (retain column53 (retain column54 (retain column55 (layer_eq5))))))))
def layer7 := replace 56 lane56 (replace 57 lane57 (replace 58 lane58 (replace 59 lane59 (replace 60 lane60 (replace 61 lane61 (replace 62 lane62 (replace 63 lane63 (layer6))))))))
theorem layer_eq7 : layer7 = packed :=
  retain column56 (retain column57 (retain column58 (retain column59 (retain column60 (retain column61 (retain column62 (retain column63 (layer_eq6))))))))
def layer8 := replace 64 lane64 (replace 65 lane65 (replace 66 lane66 (replace 67 lane67 (replace 68 lane68 (replace 69 lane69 (replace 70 lane70 (replace 71 lane71 (layer7))))))))
theorem layer_eq8 : layer8 = packed :=
  retain column64 (retain column65 (retain column66 (retain column67 (retain column68 (retain column69 (retain column70 (retain column71 (layer_eq7))))))))
def layer9 := replace 72 lane72 (replace 73 lane73 (replace 74 lane74 (replace 75 lane75 (replace 76 lane76 (replace 77 lane77 (replace 78 lane78 (replace 79 lane79 (layer8))))))))
theorem layer_eq9 : layer9 = packed :=
  retain column72 (retain column73 (retain column74 (retain column75 (retain column76 (retain column77 (retain column78 (retain column79 (layer_eq8))))))))
def layer10 := replace 80 lane80 (replace 81 lane81 (replace 82 lane82 (replace 83 lane83 (replace 84 lane84 (replace 85 lane85 (replace 86 lane86 (replace 87 lane87 (layer9))))))))
theorem layer_eq10 : layer10 = packed :=
  retain column80 (retain column81 (retain column82 (retain column83 (retain column84 (retain column85 (retain column86 (retain column87 (layer_eq9))))))))
def layer11 := replace 88 lane88 (replace 89 lane89 (replace 90 lane90 (replace 91 lane91 (replace 92 lane92 (replace 93 lane93 (replace 94 lane94 (replace 95 lane95 (layer10))))))))
theorem layer_eq11 : layer11 = packed :=
  retain column88 (retain column89 (retain column90 (retain column91 (retain column92 (retain column93 (retain column94 (retain column95 (layer_eq10))))))))
def layer12 := replace 96 lane96 (replace 97 lane97 (replace 98 lane98 (replace 99 lane99 (replace 100 lane100 (replace 101 lane101 (replace 102 lane102 (replace 103 lane103 (layer11))))))))
theorem layer_eq12 : layer12 = packed :=
  retain column96 (retain column97 (retain column98 (retain column99 (retain column100 (retain column101 (retain column102 (retain column103 (layer_eq11))))))))
def layer13 := replace 104 lane104 (replace 105 lane105 (replace 106 lane106 (replace 107 lane107 (replace 108 lane108 (replace 109 lane109 (replace 110 lane110 (replace 111 lane111 (layer12))))))))
theorem layer_eq13 : layer13 = packed :=
  retain column104 (retain column105 (retain column106 (retain column107 (retain column108 (retain column109 (retain column110 (retain column111 (layer_eq12))))))))
def layer14 := replace 112 lane112 (replace 113 lane113 (replace 114 lane114 (replace 115 lane115 (replace 116 lane116 (replace 117 lane117 (replace 118 lane118 (replace 119 lane119 (layer13))))))))
theorem layer_eq14 : layer14 = packed :=
  retain column112 (retain column113 (retain column114 (retain column115 (retain column116 (retain column117 (retain column118 (retain column119 (layer_eq13))))))))
def layer15 := replace 120 lane120 (replace 121 lane121 (replace 122 lane122 (replace 123 lane123 (replace 124 lane124 (replace 125 lane125 (replace 126 lane126 (replace 127 lane127 (layer14))))))))
theorem layer_eq15 : layer15 = packed :=
  retain column120 (retain column121 (retain column122 (retain column123 (retain column124 (retain column125 (retain column126 (retain column127 (layer_eq14))))))))
def layer16 := replace 128 lane128 (replace 129 lane129 (replace 130 lane130 (replace 131 lane131 (replace 132 lane132 (replace 133 lane133 (replace 134 lane134 (replace 135 lane135 (layer15))))))))
theorem layer_eq16 : layer16 = packed :=
  retain column128 (retain column129 (retain column130 (retain column131 (retain column132 (retain column133 (retain column134 (retain column135 (layer_eq15))))))))
def layer17 := replace 136 lane136 (replace 137 lane137 (replace 138 lane138 (replace 139 lane139 (replace 140 lane140 (replace 141 lane141 (replace 142 lane142 (replace 143 lane143 (layer16))))))))
theorem layer_eq17 : layer17 = packed :=
  retain column136 (retain column137 (retain column138 (retain column139 (retain column140 (retain column141 (retain column142 (retain column143 (layer_eq16))))))))
def layer18 := replace 144 lane144 (replace 145 lane145 (replace 146 lane146 (replace 147 lane147 (replace 148 lane148 (replace 149 lane149 (replace 150 lane150 (replace 151 lane151 (layer17))))))))
theorem layer_eq18 : layer18 = packed :=
  retain column144 (retain column145 (retain column146 (retain column147 (retain column148 (retain column149 (retain column150 (retain column151 (layer_eq17))))))))
def layer19 := replace 152 lane152 (replace 153 lane153 (replace 154 lane154 (replace 155 lane155 (replace 156 lane156 (replace 157 lane157 (replace 158 lane158 (replace 159 lane159 (layer18))))))))
theorem layer_eq19 : layer19 = packed :=
  retain column152 (retain column153 (retain column154 (retain column155 (retain column156 (retain column157 (retain column158 (retain column159 (layer_eq18))))))))
def layer20 := replace 160 lane160 (replace 161 lane161 (replace 162 lane162 (replace 163 lane163 (replace 164 lane164 (replace 165 lane165 (replace 166 lane166 (replace 167 lane167 (layer19))))))))
theorem layer_eq20 : layer20 = packed :=
  retain column160 (retain column161 (retain column162 (retain column163 (retain column164 (retain column165 (retain column166 (retain column167 (layer_eq19))))))))
def layer21 := replace 168 lane168 (replace 169 lane169 (replace 170 lane170 (replace 171 lane171 (replace 172 lane172 (replace 173 lane173 (replace 174 lane174 (replace 175 lane175 (layer20))))))))
theorem layer_eq21 : layer21 = packed :=
  retain column168 (retain column169 (retain column170 (retain column171 (retain column172 (retain column173 (retain column174 (retain column175 (layer_eq20))))))))
def layer22 := replace 176 lane176 (replace 177 lane177 (replace 178 lane178 (replace 179 lane179 (replace 180 lane180 (replace 181 lane181 (replace 182 lane182 (replace 183 lane183 (layer21))))))))
theorem layer_eq22 : layer22 = packed :=
  retain column176 (retain column177 (retain column178 (retain column179 (retain column180 (retain column181 (retain column182 (retain column183 (layer_eq21))))))))
def layer23 := replace 184 lane184 (replace 185 lane185 (replace 186 lane186 (replace 187 lane187 (replace 188 lane188 (replace 189 lane189 (replace 190 lane190 (replace 191 lane191 (layer22))))))))
theorem layer_eq23 : layer23 = packed :=
  retain column184 (retain column185 (retain column186 (retain column187 (retain column188 (retain column189 (retain column190 (retain column191 (layer_eq22))))))))
def layer24 := replace 192 lane192 (replace 193 lane193 (replace 194 lane194 (replace 195 lane195 (replace 196 lane196 (replace 197 lane197 (replace 198 lane198 (replace 199 lane199 (layer23))))))))
theorem layer_eq24 : layer24 = packed :=
  retain column192 (retain column193 (retain column194 (retain column195 (retain column196 (retain column197 (retain column198 (retain column199 (layer_eq23))))))))
def layer25 := replace 200 lane200 (replace 201 lane201 (replace 202 lane202 (replace 203 lane203 (replace 204 lane204 (replace 205 lane205 (replace 206 lane206 (replace 207 lane207 (layer24))))))))
theorem layer_eq25 : layer25 = packed :=
  retain column200 (retain column201 (retain column202 (retain column203 (retain column204 (retain column205 (retain column206 (retain column207 (layer_eq24))))))))
def layer26 := replace 208 lane208 (replace 209 lane209 (replace 210 lane210 (replace 211 lane211 (replace 212 lane212 (replace 213 lane213 (replace 214 lane214 (replace 215 lane215 (layer25))))))))
theorem layer_eq26 : layer26 = packed :=
  retain column208 (retain column209 (retain column210 (retain column211 (retain column212 (retain column213 (retain column214 (retain column215 (layer_eq25))))))))
def layer27 := replace 216 lane216 (replace 217 lane217 (replace 218 lane218 (replace 219 lane219 (replace 220 lane220 (replace 221 lane221 (replace 222 lane222 (replace 223 lane223 (layer26))))))))
theorem layer_eq27 : layer27 = packed :=
  retain column216 (retain column217 (retain column218 (retain column219 (retain column220 (retain column221 (retain column222 (retain column223 (layer_eq26))))))))
def layer28 := replace 224 lane224 (replace 225 lane225 (replace 226 lane226 (replace 227 lane227 (replace 228 lane228 (replace 229 lane229 (replace 230 lane230 (replace 231 lane231 (layer27))))))))
theorem layer_eq28 : layer28 = packed :=
  retain column224 (retain column225 (retain column226 (retain column227 (retain column228 (retain column229 (retain column230 (retain column231 (layer_eq27))))))))
def layer29 := replace 232 lane232 (replace 233 lane233 (replace 234 lane234 (replace 235 lane235 (replace 236 lane236 (replace 237 lane237 (replace 238 lane238 (replace 239 lane239 (layer28))))))))
theorem layer_eq29 : layer29 = packed :=
  retain column232 (retain column233 (retain column234 (retain column235 (retain column236 (retain column237 (retain column238 (retain column239 (layer_eq28))))))))
def layer30 := replace 240 lane240 (replace 241 lane241 (replace 242 lane242 (replace 243 lane243 (replace 244 lane244 (replace 245 lane245 (replace 246 lane246 (replace 247 lane247 (layer29))))))))
theorem layer_eq30 : layer30 = packed :=
  retain column240 (retain column241 (retain column242 (retain column243 (retain column244 (retain column245 (retain column246 (retain column247 (layer_eq29))))))))
def layer31 := replace 248 lane248 (replace 249 lane249 (replace 250 lane250 (replace 251 lane251 (replace 252 lane252 (replace 253 lane253 (replace 254 lane254 (replace 255 lane255 (layer30))))))))
theorem layer_eq31 : layer31 = packed :=
  retain column248 (retain column249 (retain column250 (retain column251 (retain column252 (retain column253 (retain column254 (retain column255 (layer_eq30))))))))
def layer32 := replace 256 lane256 (replace 257 lane257 (replace 258 lane258 (replace 259 lane259 (replace 260 lane260 (replace 261 lane261 (replace 262 lane262 (replace 263 lane263 (layer31))))))))
theorem layer_eq32 : layer32 = packed :=
  retain column256 (retain column257 (retain column258 (retain column259 (retain column260 (retain column261 (retain column262 (retain column263 (layer_eq31))))))))
def layer33 := replace 264 lane264 (replace 265 lane265 (replace 266 lane266 (replace 267 lane267 (replace 268 lane268 (replace 269 lane269 (replace 270 lane270 (replace 271 lane271 (layer32))))))))
theorem layer_eq33 : layer33 = packed :=
  retain column264 (retain column265 (retain column266 (retain column267 (retain column268 (retain column269 (retain column270 (retain column271 (layer_eq32))))))))
def layer34 := replace 272 lane272 (replace 273 lane273 (replace 274 lane274 (replace 275 lane275 (replace 276 lane276 (replace 277 lane277 (replace 278 lane278 (replace 279 lane279 (layer33))))))))
theorem layer_eq34 : layer34 = packed :=
  retain column272 (retain column273 (retain column274 (retain column275 (retain column276 (retain column277 (retain column278 (retain column279 (layer_eq33))))))))
def layer35 := replace 280 lane280 (replace 281 lane281 (replace 282 lane282 (replace 283 lane283 (replace 284 lane284 (replace 285 lane285 (replace 286 lane286 (replace 287 lane287 (layer34))))))))
theorem layer_eq35 : layer35 = packed :=
  retain column280 (retain column281 (retain column282 (retain column283 (retain column284 (retain column285 (retain column286 (retain column287 (layer_eq34))))))))
def layer36 := replace 288 lane288 (replace 289 lane289 (replace 290 lane290 (replace 291 lane291 (replace 292 lane292 (replace 293 lane293 (replace 294 lane294 (replace 295 lane295 (layer35))))))))
theorem layer_eq36 : layer36 = packed :=
  retain column288 (retain column289 (retain column290 (retain column291 (retain column292 (retain column293 (retain column294 (retain column295 (layer_eq35))))))))
def layer37 := replace 296 lane296 (replace 297 lane297 (replace 298 lane298 (replace 299 lane299 (replace 300 lane300 (replace 301 lane301 (replace 302 lane302 (replace 303 lane303 (layer36))))))))
theorem layer_eq37 : layer37 = packed :=
  retain column296 (retain column297 (retain column298 (retain column299 (retain column300 (retain column301 (retain column302 (retain column303 (layer_eq36))))))))
def layer38 := replace 304 lane304 (replace 305 lane305 (replace 306 lane306 (replace 307 lane307 (replace 308 lane308 (replace 309 lane309 (replace 310 lane310 (replace 311 lane311 (layer37))))))))
theorem layer_eq38 : layer38 = packed :=
  retain column304 (retain column305 (retain column306 (retain column307 (retain column308 (retain column309 (retain column310 (retain column311 (layer_eq37))))))))
def layer39 := replace 312 lane312 (replace 313 lane313 (replace 314 lane314 (replace 315 lane315 (replace 316 lane316 (replace 317 lane317 (replace 318 lane318 (replace 319 lane319 (layer38))))))))
theorem layer_eq39 : layer39 = packed :=
  retain column312 (retain column313 (retain column314 (retain column315 (retain column316 (retain column317 (retain column318 (retain column319 (layer_eq38))))))))
def layer40 := replace 320 lane320 (layer39)
theorem layer_eq40 : layer40 = packed :=
  retain column320 (layer_eq39)

def columns := layer40
theorem columns_eq : columns = packed := layer_eq40

end NDCSGeneral.Q3.Eleven
