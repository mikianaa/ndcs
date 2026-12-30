import NDCSGeneral.Q3.Gather0
import NDCSGeneral.Q3.Gather1
import NDCSGeneral.Q3.Gather2
import NDCSGeneral.Q3.Gather3
import NDCSGeneral.Q3.Gather4
import NDCSGeneral.Q3.Gather5
import NDCSGeneral.Q3.Gather6
import NDCSGeneral.Q3.Gather7
import NDCSGeneral.Q3.Gather8

namespace NDCSGeneral.Q3.Eleven
open DP Sieve Three Grid Twenty Pure Tail After Next
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
open Stream
set_option maxHeartbeats 35000000
set_option maxRecDepth 50000

def lines32 : Curve := line32
theorem gather32 (_nd : batch32.Nodup) :
    rows chart32 batch32 = decode lookup lines32 := by
  exact row32

def lines31 : Curve := line31 ++ lines32
theorem gather31 (nd : batch31.Nodup) :
    rows chart31 batch31 = decode lookup lines31 := by
  rw [chart31,batch31,merged _ _ _ _ nd,row31,gather32 (suffix_nd (X := window31) nd)]
  exact (List.map_append ..).symm

def lines30 : Curve := line30 ++ lines31
theorem gather30 (nd : batch30.Nodup) :
    rows chart30 batch30 = decode lookup lines30 := by
  rw [chart30,batch30,merged _ _ _ _ nd,row30,gather31 (suffix_nd (X := window30) nd)]
  exact (List.map_append ..).symm

def lines29 : Curve := line29 ++ lines30
theorem gather29 (nd : batch29.Nodup) :
    rows chart29 batch29 = decode lookup lines29 := by
  rw [chart29,batch29,merged _ _ _ _ nd,row29,gather30 (suffix_nd (X := window29) nd)]
  exact (List.map_append ..).symm

def lines28 : Curve := line28 ++ lines29
theorem gather28 (nd : batch28.Nodup) :
    rows chart28 batch28 = decode lookup lines28 := by
  rw [chart28,batch28,merged _ _ _ _ nd,row28,gather29 (suffix_nd (X := window28) nd)]
  exact (List.map_append ..).symm

def lines27 : Curve := line27 ++ lines28
theorem gather27 (nd : batch27.Nodup) :
    rows chart27 batch27 = decode lookup lines27 := by
  rw [chart27,batch27,merged _ _ _ _ nd,row27,gather28 (suffix_nd (X := window27) nd)]
  exact (List.map_append ..).symm

def lines26 : Curve := line26 ++ lines27
theorem gather26 (nd : batch26.Nodup) :
    rows chart26 batch26 = decode lookup lines26 := by
  rw [chart26,batch26,merged _ _ _ _ nd,row26,gather27 (suffix_nd (X := window26) nd)]
  exact (List.map_append ..).symm

def lines25 : Curve := line25 ++ lines26
theorem gather25 (nd : batch25.Nodup) :
    rows chart25 batch25 = decode lookup lines25 := by
  rw [chart25,batch25,merged _ _ _ _ nd,row25,gather26 (suffix_nd (X := window25) nd)]
  exact (List.map_append ..).symm

def lines24 : Curve := line24 ++ lines25
theorem gather24 (nd : batch24.Nodup) :
    rows chart24 batch24 = decode lookup lines24 := by
  rw [chart24,batch24,merged _ _ _ _ nd,row24,gather25 (suffix_nd (X := window24) nd)]
  exact (List.map_append ..).symm

def lines23 : Curve := line23 ++ lines24
theorem gather23 (nd : batch23.Nodup) :
    rows chart23 batch23 = decode lookup lines23 := by
  rw [chart23,batch23,merged _ _ _ _ nd,row23,gather24 (suffix_nd (X := window23) nd)]
  exact (List.map_append ..).symm

def lines22 : Curve := line22 ++ lines23
theorem gather22 (nd : batch22.Nodup) :
    rows chart22 batch22 = decode lookup lines22 := by
  rw [chart22,batch22,merged _ _ _ _ nd,row22,gather23 (suffix_nd (X := window22) nd)]
  exact (List.map_append ..).symm

def lines21 : Curve := line21 ++ lines22
theorem gather21 (nd : batch21.Nodup) :
    rows chart21 batch21 = decode lookup lines21 := by
  rw [chart21,batch21,merged _ _ _ _ nd,row21,gather22 (suffix_nd (X := window21) nd)]
  exact (List.map_append ..).symm

def lines20 : Curve := line20 ++ lines21
theorem gather20 (nd : batch20.Nodup) :
    rows chart20 batch20 = decode lookup lines20 := by
  rw [chart20,batch20,merged _ _ _ _ nd,row20,gather21 (suffix_nd (X := window20) nd)]
  exact (List.map_append ..).symm

def lines19 : Curve := line19 ++ lines20
theorem gather19 (nd : batch19.Nodup) :
    rows chart19 batch19 = decode lookup lines19 := by
  rw [chart19,batch19,merged _ _ _ _ nd,row19,gather20 (suffix_nd (X := window19) nd)]
  exact (List.map_append ..).symm

def lines18 : Curve := line18 ++ lines19
theorem gather18 (nd : batch18.Nodup) :
    rows chart18 batch18 = decode lookup lines18 := by
  rw [chart18,batch18,merged _ _ _ _ nd,row18,gather19 (suffix_nd (X := window18) nd)]
  exact (List.map_append ..).symm

def lines17 : Curve := line17 ++ lines18
theorem gather17 (nd : batch17.Nodup) :
    rows chart17 batch17 = decode lookup lines17 := by
  rw [chart17,batch17,merged _ _ _ _ nd,row17,gather18 (suffix_nd (X := window17) nd)]
  exact (List.map_append ..).symm

def lines16 : Curve := line16 ++ lines17
theorem gather16 (nd : batch16.Nodup) :
    rows chart16 batch16 = decode lookup lines16 := by
  rw [chart16,batch16,merged _ _ _ _ nd,row16,gather17 (suffix_nd (X := window16) nd)]
  exact (List.map_append ..).symm

def lines15 : Curve := line15 ++ lines16
theorem gather15 (nd : batch15.Nodup) :
    rows chart15 batch15 = decode lookup lines15 := by
  rw [chart15,batch15,merged _ _ _ _ nd,row15,gather16 (suffix_nd (X := window15) nd)]
  exact (List.map_append ..).symm

def lines14 : Curve := line14 ++ lines15
theorem gather14 (nd : batch14.Nodup) :
    rows chart14 batch14 = decode lookup lines14 := by
  rw [chart14,batch14,merged _ _ _ _ nd,row14,gather15 (suffix_nd (X := window14) nd)]
  exact (List.map_append ..).symm

def lines13 : Curve := line13 ++ lines14
theorem gather13 (nd : batch13.Nodup) :
    rows chart13 batch13 = decode lookup lines13 := by
  rw [chart13,batch13,merged _ _ _ _ nd,row13,gather14 (suffix_nd (X := window13) nd)]
  exact (List.map_append ..).symm

def lines12 : Curve := line12 ++ lines13
theorem gather12 (nd : batch12.Nodup) :
    rows chart12 batch12 = decode lookup lines12 := by
  rw [chart12,batch12,merged _ _ _ _ nd,row12,gather13 (suffix_nd (X := window12) nd)]
  exact (List.map_append ..).symm

def lines11 : Curve := line11 ++ lines12
theorem gather11 (nd : batch11.Nodup) :
    rows chart11 batch11 = decode lookup lines11 := by
  rw [chart11,batch11,merged _ _ _ _ nd,row11,gather12 (suffix_nd (X := window11) nd)]
  exact (List.map_append ..).symm

def lines10 : Curve := line10 ++ lines11
theorem gather10 (nd : batch10.Nodup) :
    rows chart10 batch10 = decode lookup lines10 := by
  rw [chart10,batch10,merged _ _ _ _ nd,row10,gather11 (suffix_nd (X := window10) nd)]
  exact (List.map_append ..).symm

def lines9 : Curve := line9 ++ lines10
theorem gather9 (nd : batch9.Nodup) :
    rows chart9 batch9 = decode lookup lines9 := by
  rw [chart9,batch9,merged _ _ _ _ nd,row9,gather10 (suffix_nd (X := window9) nd)]
  exact (List.map_append ..).symm

def lines8 : Curve := line8 ++ lines9
theorem gather8 (nd : batch8.Nodup) :
    rows chart8 batch8 = decode lookup lines8 := by
  rw [chart8,batch8,merged _ _ _ _ nd,row8,gather9 (suffix_nd (X := window8) nd)]
  exact (List.map_append ..).symm

def lines7 : Curve := line7 ++ lines8
theorem gather7 (nd : batch7.Nodup) :
    rows chart7 batch7 = decode lookup lines7 := by
  rw [chart7,batch7,merged _ _ _ _ nd,row7,gather8 (suffix_nd (X := window7) nd)]
  exact (List.map_append ..).symm

def lines6 : Curve := line6 ++ lines7
theorem gather6 (nd : batch6.Nodup) :
    rows chart6 batch6 = decode lookup lines6 := by
  rw [chart6,batch6,merged _ _ _ _ nd,row6,gather7 (suffix_nd (X := window6) nd)]
  exact (List.map_append ..).symm

def lines5 : Curve := line5 ++ lines6
theorem gather5 (nd : batch5.Nodup) :
    rows chart5 batch5 = decode lookup lines5 := by
  rw [chart5,batch5,merged _ _ _ _ nd,row5,gather6 (suffix_nd (X := window5) nd)]
  exact (List.map_append ..).symm

def lines4 : Curve := line4 ++ lines5
theorem gather4 (nd : batch4.Nodup) :
    rows chart4 batch4 = decode lookup lines4 := by
  rw [chart4,batch4,merged _ _ _ _ nd,row4,gather5 (suffix_nd (X := window4) nd)]
  exact (List.map_append ..).symm

def lines3 : Curve := line3 ++ lines4
theorem gather3 (nd : batch3.Nodup) :
    rows chart3 batch3 = decode lookup lines3 := by
  rw [chart3,batch3,merged _ _ _ _ nd,row3,gather4 (suffix_nd (X := window3) nd)]
  exact (List.map_append ..).symm

def lines2 : Curve := line2 ++ lines3
theorem gather2 (nd : batch2.Nodup) :
    rows chart2 batch2 = decode lookup lines2 := by
  rw [chart2,batch2,merged _ _ _ _ nd,row2,gather3 (suffix_nd (X := window2) nd)]
  exact (List.map_append ..).symm

def lines1 : Curve := line1 ++ lines2
theorem gather1 (nd : batch1.Nodup) :
    rows chart1 batch1 = decode lookup lines1 := by
  rw [chart1,batch1,merged _ _ _ _ nd,row1,gather2 (suffix_nd (X := window1) nd)]
  exact (List.map_append ..).symm

def lines0 : Curve := line0 ++ lines1
theorem gather0 (nd : batch0.Nodup) :
    rows chart0 batch0 = decode lookup lines0 := by
  rw [chart0,batch0,merged _ _ _ _ nd,row0,gather1 (suffix_nd (X := window0) nd)]
  exact (List.map_append ..).symm

def pooled : Curve := [(0, 52631578947368421), (1, 47619047619047619), (2, 2438528754318228), (3, 37037037037037037), (4, 3608229538909898), (5, 88113053453233), (6, 34482758620689655), (7, 4592136182358703), (8, 202768946040394), (9, 2981053207266), (10, 32258064516129032), (11, 5368159565107074), (12, 333241609276856), (13, 9197907236001), (14, 436049591203), (15, 28571428571428571), (16, 5642120177856084), (17, 443623852051433), (18, 17465574185147), (19, 9211101561), (20, 55944055944055944), (21, 6816186680556744), (22, 635701777731496), (23, 31656958888013), (24, 4906681828752), (25, 787465258994), (26, 83381470714), (27, 6514973282800584), (28, 706913740889455), (29, 42724479868310), (30, 9215001978), (31, 45666839647119875), (32, 13224632157701904), (33, 825730569450814), (34, 57459198474012), (35, 99063294765), (36, 43030169), (37, 859755998902446), (38, 145635343089737), (39, 7748571175951), (40, 1018572309974), (41, 539587), (42, 19607843137254878), (43, 6322671711791221), (44, 913638872424113), (45, 20408163265305949), (46, 6963592408474808), (47, 1075036618855592), (48, 99716704117065), (49, 6124673923736), (50, 281981806202), (51, 59706036265), (52, 620508228), (53, 207564669), (54, 18181818181817516), (55, 6559079954936442), (56, 1079584693697896), (57, 107854751368607), (58, 7225086874080), (59, 1319624743733), (60, 16949152542371004), (61, 12475585742878653), (62, 1113240856520549), (63, 242360270454628), (64, 18019401822050), (65, 15384615384611186), (66, 1105187855464637), (67, 33937302272044055), (68, 7175693312465097), (69, 1362450499517738), (70, 160260109059645), (71, 12954010557409), (72, 7330698456838), (73, 6980034450556413), (74, 2834653304542151), (75, 171449608388575), (76, 14663636503430), (77, 1016744153194), (78, 3362519989), (79, 30798389007249646), (80, 7007001327777286), (81, 596554103839760), (82, 16847419977555), (83, 20278140335008493), (84, 2977260792046494), (85, 39368305966395), (86, 28191383759938749), (87, 1521492979542625), (88, 422524741732452), (89, 22489637639211), (90, 11494252873384168), (91, 16663423909280805), (92, 4022927201512364), (93, 67121912575360), (94, 5493053743746), (95, 27265228755208927), (96, 415618760423393), (97, 64396746863), (98, 20890001087071240), (99, 11154041079906715), (100, 1465857915181909), (101, 1166191356156396), (102, 26986036929119), (103, 9944854900273), (104, 706286738635), (105, 5482889306221541), (106, 26581935474686), (107, 43982063304432764), (108, 5328882157042561), (109, 56942026347268), (110, 19547372368908304), (111, 89900407356338), (112, 8729783084082), (113, 2641596103045864), (114, 472783261692702), (115, 10101010099115732), (116, 1695641653298895), (117, 631255778189379), (118, 40864161378183), (119, 42763082940885), (120, 1061369555310), (121, 508345666839), (122, 36306565165763205), (123, 32509354620082898), (124, 8226167514549693), (125, 43039040338427), (126, 621938059247173), (127, 265761340009035), (128, 6487748780160), (129, 1837148829871002), (130, 23029956110873172), (131, 12694428273570627), (132, 26328470367708940), (133, 57638037498884742), (134, 89309892742655), (135, 39197161746551), (136, 300401334527512), (137, 278401548940025), (138, 1182720568765606), (139, 354184835289), (140, 11756611465586743), (141, 1666516156138761), (142, 287485742950400), (143, 17019494380597750), (144, 4068517657395809), (145, 6903857328973538), (146, 1876077567671681), (147, 50615627357382), (148, 46922747284513), (149, 4920689225927), (150, 36420022448923423), (151, 261209793131973), (152, 38608141243351353), (153, 7469756894139086), (154, 1461244919298049), (155, 253483250090551), (156, 20732902433806), (157, 3027006109303), (158, 6826446480832), (159, 4784688975142508), (160, 3620518342771596), (161, 1338387529675655), (162, 324110872758372), (163, 57353787123595), (164, 7906944098812), (165, 884247466913), (166, 82473874394), (167, 10638598824087664), (168, 18233752426463807), (169, 65778751801916), (170, 75892993564896), (171, 2094853345220), (172, 197843254205), (173, 1834238614492041), (174, 918699453332416), (175, 19732226218195850), (176, 39152896360983335), (177, 1090626050684), (178, 210880925020), (179, 5611567198946), (180, 1162612925938), (181, 73886615223295356), (182, 3071208818909434), (183, 20165762871), (184, 156588157363080), (185, 23422620917310), (186, 17994161904604941), (187, 17373568255120161), (188, 2133194841441), (189, 2239300764544434), (190, 830510288945605), (191, 224683790756), (192, 41767561601104441), (193, 623691660409367), (194, 1703181096622308), (195, 39463930169649), (196, 2949852453871018), (197, 54411301890436001), (198, 1303512454362), (199, 33246465877062909), (200, 40122778870814647), (201, 7638959608569393), (202, 3905032194068372), (203, 326841400924865), (204, 198523951029581), (205, 1440743462475), (206, 480130677690), (207, 7059313062012), (208, 2636280285307), (209, 187165567701120), (210, 1397646457423), (211, 11739440888881643), (212, 17220125132336), (213, 674919763148013), (214, 16659691054229030), (215, 1687799837711506), (216, 4203243790049937), (217, 2597402506599810), (218, 2371724793044917), (219, 1066858697238146), (220, 317075226873650), (221, 69467226602108), (222, 11964074371417), (223, 1686953749786), (224, 200271480923), (225, 5684208443592981), (226, 761354663490195), (227, 8256108672915), (228, 2515867669073), (229, 199318409208957), (230, 9868373645098621), (231, 59481336563307880), (232, 16613542677609), (233, 709432014081181), (234, 275080088113), (235, 4633580586713), (236, 74412284690518), (237, 2111004782486747), (238, 2355109786346475), (239, 214433734789568), (240, 27011727414073073), (241, 890291713709), (242, 25058092359173938), (243, 3432361286657), (244, 234036360569872), (245, 1144746075368499), (246, 51763606674), (247, 34022243465947132), (248, 4571924562818867), (249, 2577579267509), (250, 47899823572319668), (251, 3822444675914187), (252, 30533411990371749), (253, 20870498514289328), (254, 12128111007977007), (255, 6381187968079965), (256, 208202839577450), (257, 416769014990928), (258, 25859827637127), (259, 1460321068146), (260, 1132451348814), (261, 340005336944699), (262, 4144312505690), (263, 1545377699214087), (264, 42383907753507), (265, 26708872786437971), (266, 12273154216527980), (267, 3848768108696), (268, 1924549773166022), (269, 2863129902168456), (270, 4507467956101994), (271, 2365986636154188), (272, 824688105577705), (273, 212977982618400), (274, 43459803490119), (275, 7298180099100), (276, 1037302299971), (277, 42322642772), (278, 85233992155), (279, 11209721200253320), (280, 620219136166847), (281, 16551916389487), (282, 415438687750), (283, 43798784851986), (284, 8583412920330917), (285, 1052435703404), (286, 28808237665444298), (287, 1440418442812869), (288, 71058478469259), (289, 6254152357073871), (290, 2976503701962), (291, 3961070618792015), (292, 11230706666223727), (293, 354762460147157), (294, 34216052978690790), (295, 18935999465957), (296, 108296767611891), (297, 11043459666621900), (298, 29000019817192764), (299, 14217646528227743), (300, 482018707609546), (301, 100845895922), (302, 54026335245878983), (303, 15313338062739796), (304, 39010035496038062), (305, 21958894687759540), (306, 689753662357960), (307, 2895899011848739), (308, 776547639036960), (309, 32434434399281), (310, 20787033512485), (311, 1800010642092), (312, 402929019079), (313, 11026971015831151), (314, 114450805973864), (315, 1485938238721), (316, 7680352387686578), (317, 492549539814432), (318, 2797443761602), (319, 465803589512285), (320, 278534915980534), (321, 3234801054443638), (322, 2743721842353224), (323, 1089059291686415), (324, 321317221093647), (325, 75149884455965), (326, 14511117529753), (327, 2379265497785), (328, 338609353676), (329, 42424019920), (330, 1097598163971793), (331, 13155566314460742), (332, 5319776733891153), (333, 34256810561502), (334, 882124945456), (335, 671556153069), (336, 10090597878683), (337, 3190511835874776), (338, 1676755721526523), (339, 6988166393152439), (340, 69505616426759), (341, 6451571594646662), (342, 32178099326191), (343, 240934957686325), (344, 17690249121056017), (345, 948726893095506), (346, 26728506157477963), (347, 487802328215), (348, 2535443395140608), (349, 19905998690403), (350, 179569480602), (351, 1623055796271770), (352, 6968688416743319), (353, 114271196535348), (354, 6640819886024896), (355, 20850884798769683), (356, 15527832481123448), (357, 5036831409959590), (358, 127225092402033), (359, 171002385614711), (360, 50150467962389), (361, 2365783450146), (362, 841358544202), (363, 730724775387481), (364, 22559177610262678), (365, 5542814154681), (366, 53521045808725), (367, 439737281139645), (368, 162047744083), (369, 52051465063024), (370, 96682112167), (371, 348752340312634), (372, 1098310494892220), (373, 1362164312726249), (374, 827891041761211), (375, 272979418818596), (376, 71506150872077), (377, 15497972142412), (378, 2858319194410), (379, 458554382479), (380, 64901353186), (381, 1686079301215655), (382, 9139496346005637), (383, 114301000092187), (384, 1073562618429), (385, 28942582779745), (386, 131789162285223)]
theorem pooled_check : sameCurve lines0 pooled := by decide +kernel

def groups := decode lookup pooled

theorem pooled_book (Q : QuoteFn) (C : Curve) :
    Deep.receipts Q C chart0 10 (segment 23 4977) = Deep.rebate Q C groups := by
  have eq : segment 23 4977 = batch0 := by decide +kernel
  have nd := strip_nd 23 4977
  rw [strip_segment (by decide),eq] at nd
  rw [collected,eq,gather0 nd]
  exact combine_rows _ pooled_check _ _

end NDCSGeneral.Q3.Eleven
