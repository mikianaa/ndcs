import NDCSGeneral.Q3.PriceLaw
namespace NDCSGeneral.Q3.Eleven.Factor
open DP Sieve Three Grid Twenty Pure Tail After Next
set_option maxHeartbeats 26000000
set_option maxRecDepth 30000

abbrev Trio := Vec × Vec × Vec
def sum3 (X Y Z : Vec) : Vec :=
  ⟨X.a+Y.a+Z.a,X.b+Y.b+Z.b,X.c+Y.c+Z.c,X.d+Y.d+Z.d⟩
def choice0 : Vec := ⟨5,3,1,1⟩
def choice1 : Vec := ⟨3,5,1,1⟩
def choice2 : Vec := ⟨3,3,3,1⟩
def choice3 : Vec := ⟨3,3,1,3⟩
def choice4 : Vec := ⟨3,1,3,3⟩
def choice5 : Vec := ⟨1,3,3,3⟩
def choice6 : Vec := ⟨1,1,5,3⟩
def choice7 : Vec := ⟨1,1,3,5⟩
def cluster0 : Vec × List Trio := (⟨15,9,3,3⟩,[(choice0,choice0,choice0)])
def cluster1 : Vec × List Trio := (⟨13,11,3,3⟩,[(choice0,choice0,choice1),(choice0,choice1,choice0),(choice1,choice0,choice0)])
def cluster2 : Vec × List Trio := (⟨13,9,5,3⟩,[(choice0,choice0,choice2),(choice0,choice2,choice0),(choice2,choice0,choice0)])
def cluster3 : Vec × List Trio := (⟨13,9,3,5⟩,[(choice0,choice0,choice3),(choice0,choice3,choice0),(choice3,choice0,choice0)])
def cluster4 : Vec × List Trio := (⟨13,7,5,5⟩,[(choice0,choice0,choice4),(choice0,choice4,choice0),(choice4,choice0,choice0)])
def cluster5 : Vec × List Trio := (⟨11,9,5,5⟩,[(choice0,choice0,choice5),(choice0,choice1,choice4),(choice0,choice2,choice3),(choice0,choice3,choice2),(choice0,choice4,choice1),(choice0,choice5,choice0),(choice1,choice0,choice4),(choice1,choice4,choice0),(choice2,choice0,choice3),(choice2,choice3,choice0),(choice3,choice0,choice2),(choice3,choice2,choice0),(choice4,choice0,choice1),(choice4,choice1,choice0),(choice5,choice0,choice0)])
def cluster6 : Vec × List Trio := (⟨11,7,7,5⟩,[(choice0,choice0,choice6),(choice0,choice2,choice4),(choice0,choice4,choice2),(choice0,choice6,choice0),(choice2,choice0,choice4),(choice2,choice4,choice0),(choice4,choice0,choice2),(choice4,choice2,choice0),(choice6,choice0,choice0)])
def cluster7 : Vec × List Trio := (⟨11,7,5,7⟩,[(choice0,choice0,choice7),(choice0,choice3,choice4),(choice0,choice4,choice3),(choice0,choice7,choice0),(choice3,choice0,choice4),(choice3,choice4,choice0),(choice4,choice0,choice3),(choice4,choice3,choice0),(choice7,choice0,choice0)])
def cluster8 : Vec × List Trio := (⟨11,13,3,3⟩,[(choice0,choice1,choice1),(choice1,choice0,choice1),(choice1,choice1,choice0)])
def cluster9 : Vec × List Trio := (⟨11,11,5,3⟩,[(choice0,choice1,choice2),(choice0,choice2,choice1),(choice1,choice0,choice2),(choice1,choice2,choice0),(choice2,choice0,choice1),(choice2,choice1,choice0)])
def cluster10 : Vec × List Trio := (⟨11,11,3,5⟩,[(choice0,choice1,choice3),(choice0,choice3,choice1),(choice1,choice0,choice3),(choice1,choice3,choice0),(choice3,choice0,choice1),(choice3,choice1,choice0)])
def cluster11 : Vec × List Trio := (⟨9,11,5,5⟩,[(choice0,choice1,choice5),(choice0,choice5,choice1),(choice1,choice0,choice5),(choice1,choice1,choice4),(choice1,choice2,choice3),(choice1,choice3,choice2),(choice1,choice4,choice1),(choice1,choice5,choice0),(choice2,choice1,choice3),(choice2,choice3,choice1),(choice3,choice1,choice2),(choice3,choice2,choice1),(choice4,choice1,choice1),(choice5,choice0,choice1),(choice5,choice1,choice0)])
def cluster12 : Vec × List Trio := (⟨9,9,7,5⟩,[(choice0,choice1,choice6),(choice0,choice2,choice5),(choice0,choice5,choice2),(choice0,choice6,choice1),(choice1,choice0,choice6),(choice1,choice2,choice4),(choice1,choice4,choice2),(choice1,choice6,choice0),(choice2,choice0,choice5),(choice2,choice1,choice4),(choice2,choice2,choice3),(choice2,choice3,choice2),(choice2,choice4,choice1),(choice2,choice5,choice0),(choice3,choice2,choice2),(choice4,choice1,choice2),(choice4,choice2,choice1),(choice5,choice0,choice2),(choice5,choice2,choice0),(choice6,choice0,choice1),(choice6,choice1,choice0)])
def cluster13 : Vec × List Trio := (⟨9,9,5,7⟩,[(choice0,choice1,choice7),(choice0,choice3,choice5),(choice0,choice5,choice3),(choice0,choice7,choice1),(choice1,choice0,choice7),(choice1,choice3,choice4),(choice1,choice4,choice3),(choice1,choice7,choice0),(choice2,choice3,choice3),(choice3,choice0,choice5),(choice3,choice1,choice4),(choice3,choice2,choice3),(choice3,choice3,choice2),(choice3,choice4,choice1),(choice3,choice5,choice0),(choice4,choice1,choice3),(choice4,choice3,choice1),(choice5,choice0,choice3),(choice5,choice3,choice0),(choice7,choice0,choice1),(choice7,choice1,choice0)])
def cluster14 : Vec × List Trio := (⟨11,9,7,3⟩,[(choice0,choice2,choice2),(choice2,choice0,choice2),(choice2,choice2,choice0)])
def cluster15 : Vec × List Trio := (⟨9,7,9,5⟩,[(choice0,choice2,choice6),(choice0,choice6,choice2),(choice2,choice0,choice6),(choice2,choice2,choice4),(choice2,choice4,choice2),(choice2,choice6,choice0),(choice4,choice2,choice2),(choice6,choice0,choice2),(choice6,choice2,choice0)])
def cluster16 : Vec × List Trio := (⟨9,7,7,7⟩,[(choice0,choice2,choice7),(choice0,choice3,choice6),(choice0,choice4,choice5),(choice0,choice5,choice4),(choice0,choice6,choice3),(choice0,choice7,choice2),(choice1,choice4,choice4),(choice2,choice0,choice7),(choice2,choice3,choice4),(choice2,choice4,choice3),(choice2,choice7,choice0),(choice3,choice0,choice6),(choice3,choice2,choice4),(choice3,choice4,choice2),(choice3,choice6,choice0),(choice4,choice0,choice5),(choice4,choice1,choice4),(choice4,choice2,choice3),(choice4,choice3,choice2),(choice4,choice4,choice1),(choice4,choice5,choice0),(choice5,choice0,choice4),(choice5,choice4,choice0),(choice6,choice0,choice3),(choice6,choice3,choice0),(choice7,choice0,choice2),(choice7,choice2,choice0)])
def cluster17 : Vec × List Trio := (⟨11,9,3,7⟩,[(choice0,choice3,choice3),(choice3,choice0,choice3),(choice3,choice3,choice0)])
def cluster18 : Vec × List Trio := (⟨9,7,5,9⟩,[(choice0,choice3,choice7),(choice0,choice7,choice3),(choice3,choice0,choice7),(choice3,choice3,choice4),(choice3,choice4,choice3),(choice3,choice7,choice0),(choice4,choice3,choice3),(choice7,choice0,choice3),(choice7,choice3,choice0)])
def cluster19 : Vec × List Trio := (⟨11,5,7,7⟩,[(choice0,choice4,choice4),(choice4,choice0,choice4),(choice4,choice4,choice0)])
def cluster20 : Vec × List Trio := (⟨9,5,9,7⟩,[(choice0,choice4,choice6),(choice0,choice6,choice4),(choice2,choice4,choice4),(choice4,choice0,choice6),(choice4,choice2,choice4),(choice4,choice4,choice2),(choice4,choice6,choice0),(choice6,choice0,choice4),(choice6,choice4,choice0)])
def cluster21 : Vec × List Trio := (⟨9,5,7,9⟩,[(choice0,choice4,choice7),(choice0,choice7,choice4),(choice3,choice4,choice4),(choice4,choice0,choice7),(choice4,choice3,choice4),(choice4,choice4,choice3),(choice4,choice7,choice0),(choice7,choice0,choice4),(choice7,choice4,choice0)])
def cluster22 : Vec × List Trio := (⟨7,9,7,7⟩,[(choice0,choice5,choice5),(choice1,choice2,choice7),(choice1,choice3,choice6),(choice1,choice4,choice5),(choice1,choice5,choice4),(choice1,choice6,choice3),(choice1,choice7,choice2),(choice2,choice1,choice7),(choice2,choice3,choice5),(choice2,choice5,choice3),(choice2,choice7,choice1),(choice3,choice1,choice6),(choice3,choice2,choice5),(choice3,choice5,choice2),(choice3,choice6,choice1),(choice4,choice1,choice5),(choice4,choice5,choice1),(choice5,choice0,choice5),(choice5,choice1,choice4),(choice5,choice2,choice3),(choice5,choice3,choice2),(choice5,choice4,choice1),(choice5,choice5,choice0),(choice6,choice1,choice3),(choice6,choice3,choice1),(choice7,choice1,choice2),(choice7,choice2,choice1)])
def cluster23 : Vec × List Trio := (⟨7,7,9,7⟩,[(choice0,choice5,choice6),(choice0,choice6,choice5),(choice1,choice4,choice6),(choice1,choice6,choice4),(choice2,choice2,choice7),(choice2,choice3,choice6),(choice2,choice4,choice5),(choice2,choice5,choice4),(choice2,choice6,choice3),(choice2,choice7,choice2),(choice3,choice2,choice6),(choice3,choice6,choice2),(choice4,choice1,choice6),(choice4,choice2,choice5),(choice4,choice5,choice2),(choice4,choice6,choice1),(choice5,choice0,choice6),(choice5,choice2,choice4),(choice5,choice4,choice2),(choice5,choice6,choice0),(choice6,choice0,choice5),(choice6,choice1,choice4),(choice6,choice2,choice3),(choice6,choice3,choice2),(choice6,choice4,choice1),(choice6,choice5,choice0),(choice7,choice2,choice2)])
def cluster24 : Vec × List Trio := (⟨7,7,7,9⟩,[(choice0,choice5,choice7),(choice0,choice7,choice5),(choice1,choice4,choice7),(choice1,choice7,choice4),(choice2,choice3,choice7),(choice2,choice7,choice3),(choice3,choice2,choice7),(choice3,choice3,choice6),(choice3,choice4,choice5),(choice3,choice5,choice4),(choice3,choice6,choice3),(choice3,choice7,choice2),(choice4,choice1,choice7),(choice4,choice3,choice5),(choice4,choice5,choice3),(choice4,choice7,choice1),(choice5,choice0,choice7),(choice5,choice3,choice4),(choice5,choice4,choice3),(choice5,choice7,choice0),(choice6,choice3,choice3),(choice7,choice0,choice5),(choice7,choice1,choice4),(choice7,choice2,choice3),(choice7,choice3,choice2),(choice7,choice4,choice1),(choice7,choice5,choice0)])
def cluster25 : Vec × List Trio := (⟨7,5,11,7⟩,[(choice0,choice6,choice6),(choice2,choice4,choice6),(choice2,choice6,choice4),(choice4,choice2,choice6),(choice4,choice6,choice2),(choice6,choice0,choice6),(choice6,choice2,choice4),(choice6,choice4,choice2),(choice6,choice6,choice0)])
def cluster26 : Vec × List Trio := (⟨7,5,9,9⟩,[(choice0,choice6,choice7),(choice0,choice7,choice6),(choice2,choice4,choice7),(choice2,choice7,choice4),(choice3,choice4,choice6),(choice3,choice6,choice4),(choice4,choice2,choice7),(choice4,choice3,choice6),(choice4,choice4,choice5),(choice4,choice5,choice4),(choice4,choice6,choice3),(choice4,choice7,choice2),(choice5,choice4,choice4),(choice6,choice0,choice7),(choice6,choice3,choice4),(choice6,choice4,choice3),(choice6,choice7,choice0),(choice7,choice0,choice6),(choice7,choice2,choice4),(choice7,choice4,choice2),(choice7,choice6,choice0)])
def cluster27 : Vec × List Trio := (⟨7,5,7,11⟩,[(choice0,choice7,choice7),(choice3,choice4,choice7),(choice3,choice7,choice4),(choice4,choice3,choice7),(choice4,choice7,choice3),(choice7,choice0,choice7),(choice7,choice3,choice4),(choice7,choice4,choice3),(choice7,choice7,choice0)])
def cluster28 : Vec × List Trio := (⟨9,15,3,3⟩,[(choice1,choice1,choice1)])
def cluster29 : Vec × List Trio := (⟨9,13,5,3⟩,[(choice1,choice1,choice2),(choice1,choice2,choice1),(choice2,choice1,choice1)])
def cluster30 : Vec × List Trio := (⟨9,13,3,5⟩,[(choice1,choice1,choice3),(choice1,choice3,choice1),(choice3,choice1,choice1)])
def cluster31 : Vec × List Trio := (⟨7,13,5,5⟩,[(choice1,choice1,choice5),(choice1,choice5,choice1),(choice5,choice1,choice1)])
def cluster32 : Vec × List Trio := (⟨7,11,7,5⟩,[(choice1,choice1,choice6),(choice1,choice2,choice5),(choice1,choice5,choice2),(choice1,choice6,choice1),(choice2,choice1,choice5),(choice2,choice5,choice1),(choice5,choice1,choice2),(choice5,choice2,choice1),(choice6,choice1,choice1)])
def cluster33 : Vec × List Trio := (⟨7,11,5,7⟩,[(choice1,choice1,choice7),(choice1,choice3,choice5),(choice1,choice5,choice3),(choice1,choice7,choice1),(choice3,choice1,choice5),(choice3,choice5,choice1),(choice5,choice1,choice3),(choice5,choice3,choice1),(choice7,choice1,choice1)])
def cluster34 : Vec × List Trio := (⟨9,11,7,3⟩,[(choice1,choice2,choice2),(choice2,choice1,choice2),(choice2,choice2,choice1)])
def cluster35 : Vec × List Trio := (⟨7,9,9,5⟩,[(choice1,choice2,choice6),(choice1,choice6,choice2),(choice2,choice1,choice6),(choice2,choice2,choice5),(choice2,choice5,choice2),(choice2,choice6,choice1),(choice5,choice2,choice2),(choice6,choice1,choice2),(choice6,choice2,choice1)])
def cluster36 : Vec × List Trio := (⟨9,11,3,7⟩,[(choice1,choice3,choice3),(choice3,choice1,choice3),(choice3,choice3,choice1)])
def cluster37 : Vec × List Trio := (⟨7,9,5,9⟩,[(choice1,choice3,choice7),(choice1,choice7,choice3),(choice3,choice1,choice7),(choice3,choice3,choice5),(choice3,choice5,choice3),(choice3,choice7,choice1),(choice5,choice3,choice3),(choice7,choice1,choice3),(choice7,choice3,choice1)])
def cluster38 : Vec × List Trio := (⟨5,11,7,7⟩,[(choice1,choice5,choice5),(choice5,choice1,choice5),(choice5,choice5,choice1)])
def cluster39 : Vec × List Trio := (⟨5,9,9,7⟩,[(choice1,choice5,choice6),(choice1,choice6,choice5),(choice2,choice5,choice5),(choice5,choice1,choice6),(choice5,choice2,choice5),(choice5,choice5,choice2),(choice5,choice6,choice1),(choice6,choice1,choice5),(choice6,choice5,choice1)])
def cluster40 : Vec × List Trio := (⟨5,9,7,9⟩,[(choice1,choice5,choice7),(choice1,choice7,choice5),(choice3,choice5,choice5),(choice5,choice1,choice7),(choice5,choice3,choice5),(choice5,choice5,choice3),(choice5,choice7,choice1),(choice7,choice1,choice5),(choice7,choice5,choice1)])
def cluster41 : Vec × List Trio := (⟨5,7,11,7⟩,[(choice1,choice6,choice6),(choice2,choice5,choice6),(choice2,choice6,choice5),(choice5,choice2,choice6),(choice5,choice6,choice2),(choice6,choice1,choice6),(choice6,choice2,choice5),(choice6,choice5,choice2),(choice6,choice6,choice1)])
def cluster42 : Vec × List Trio := (⟨5,7,9,9⟩,[(choice1,choice6,choice7),(choice1,choice7,choice6),(choice2,choice5,choice7),(choice2,choice7,choice5),(choice3,choice5,choice6),(choice3,choice6,choice5),(choice4,choice5,choice5),(choice5,choice2,choice7),(choice5,choice3,choice6),(choice5,choice4,choice5),(choice5,choice5,choice4),(choice5,choice6,choice3),(choice5,choice7,choice2),(choice6,choice1,choice7),(choice6,choice3,choice5),(choice6,choice5,choice3),(choice6,choice7,choice1),(choice7,choice1,choice6),(choice7,choice2,choice5),(choice7,choice5,choice2),(choice7,choice6,choice1)])
def cluster43 : Vec × List Trio := (⟨5,7,7,11⟩,[(choice1,choice7,choice7),(choice3,choice5,choice7),(choice3,choice7,choice5),(choice5,choice3,choice7),(choice5,choice7,choice3),(choice7,choice1,choice7),(choice7,choice3,choice5),(choice7,choice5,choice3),(choice7,choice7,choice1)])
def cluster44 : Vec × List Trio := (⟨9,9,9,3⟩,[(choice2,choice2,choice2)])
def cluster45 : Vec × List Trio := (⟨7,7,11,5⟩,[(choice2,choice2,choice6),(choice2,choice6,choice2),(choice6,choice2,choice2)])
def cluster46 : Vec × List Trio := (⟨5,5,13,7⟩,[(choice2,choice6,choice6),(choice6,choice2,choice6),(choice6,choice6,choice2)])
def cluster47 : Vec × List Trio := (⟨5,5,11,9⟩,[(choice2,choice6,choice7),(choice2,choice7,choice6),(choice3,choice6,choice6),(choice4,choice5,choice6),(choice4,choice6,choice5),(choice5,choice4,choice6),(choice5,choice6,choice4),(choice6,choice2,choice7),(choice6,choice3,choice6),(choice6,choice4,choice5),(choice6,choice5,choice4),(choice6,choice6,choice3),(choice6,choice7,choice2),(choice7,choice2,choice6),(choice7,choice6,choice2)])
def cluster48 : Vec × List Trio := (⟨5,5,9,11⟩,[(choice2,choice7,choice7),(choice3,choice6,choice7),(choice3,choice7,choice6),(choice4,choice5,choice7),(choice4,choice7,choice5),(choice5,choice4,choice7),(choice5,choice7,choice4),(choice6,choice3,choice7),(choice6,choice7,choice3),(choice7,choice2,choice7),(choice7,choice3,choice6),(choice7,choice4,choice5),(choice7,choice5,choice4),(choice7,choice6,choice3),(choice7,choice7,choice2)])
def cluster49 : Vec × List Trio := (⟨9,9,3,9⟩,[(choice3,choice3,choice3)])
def cluster50 : Vec × List Trio := (⟨7,7,5,11⟩,[(choice3,choice3,choice7),(choice3,choice7,choice3),(choice7,choice3,choice3)])
def cluster51 : Vec × List Trio := (⟨5,5,7,13⟩,[(choice3,choice7,choice7),(choice7,choice3,choice7),(choice7,choice7,choice3)])
def cluster52 : Vec × List Trio := (⟨9,3,9,9⟩,[(choice4,choice4,choice4)])
def cluster53 : Vec × List Trio := (⟨7,3,11,9⟩,[(choice4,choice4,choice6),(choice4,choice6,choice4),(choice6,choice4,choice4)])
def cluster54 : Vec × List Trio := (⟨7,3,9,11⟩,[(choice4,choice4,choice7),(choice4,choice7,choice4),(choice7,choice4,choice4)])
def cluster55 : Vec × List Trio := (⟨5,3,13,9⟩,[(choice4,choice6,choice6),(choice6,choice4,choice6),(choice6,choice6,choice4)])
def cluster56 : Vec × List Trio := (⟨5,3,11,11⟩,[(choice4,choice6,choice7),(choice4,choice7,choice6),(choice6,choice4,choice7),(choice6,choice7,choice4),(choice7,choice4,choice6),(choice7,choice6,choice4)])
def cluster57 : Vec × List Trio := (⟨5,3,9,13⟩,[(choice4,choice7,choice7),(choice7,choice4,choice7),(choice7,choice7,choice4)])
def cluster58 : Vec × List Trio := (⟨3,9,9,9⟩,[(choice5,choice5,choice5)])
def cluster59 : Vec × List Trio := (⟨3,7,11,9⟩,[(choice5,choice5,choice6),(choice5,choice6,choice5),(choice6,choice5,choice5)])
def cluster60 : Vec × List Trio := (⟨3,7,9,11⟩,[(choice5,choice5,choice7),(choice5,choice7,choice5),(choice7,choice5,choice5)])
def cluster61 : Vec × List Trio := (⟨3,5,13,9⟩,[(choice5,choice6,choice6),(choice6,choice5,choice6),(choice6,choice6,choice5)])
def cluster62 : Vec × List Trio := (⟨3,5,11,11⟩,[(choice5,choice6,choice7),(choice5,choice7,choice6),(choice6,choice5,choice7),(choice6,choice7,choice5),(choice7,choice5,choice6),(choice7,choice6,choice5)])
def cluster63 : Vec × List Trio := (⟨3,5,9,13⟩,[(choice5,choice7,choice7),(choice7,choice5,choice7),(choice7,choice7,choice5)])
def cluster64 : Vec × List Trio := (⟨3,3,15,9⟩,[(choice6,choice6,choice6)])
def cluster65 : Vec × List Trio := (⟨3,3,13,11⟩,[(choice6,choice6,choice7),(choice6,choice7,choice6),(choice7,choice6,choice6)])
def cluster66 : Vec × List Trio := (⟨3,3,11,13⟩,[(choice6,choice7,choice7),(choice7,choice6,choice7),(choice7,choice7,choice6)])
def cluster67 : Vec × List Trio := (⟨3,3,9,15⟩,[(choice7,choice7,choice7)])
def groups := [cluster0,cluster1,cluster2,cluster3,cluster4,cluster5,cluster6,cluster7,cluster8,cluster9,cluster10,cluster11,cluster12,cluster13,cluster14,cluster15,cluster16,cluster17,cluster18,cluster19,cluster20,cluster21,cluster22,cluster23,cluster24,cluster25,cluster26,cluster27,cluster28,cluster29,cluster30,cluster31,cluster32,cluster33,cluster34,cluster35,cluster36,cluster37,cluster38,cluster39,cluster40,cluster41,cluster42,cluster43,cluster44,cluster45,cluster46,cluster47,cluster48,cluster49,cluster50,cluster51,cluster52,cluster53,cluster54,cluster55,cluster56,cluster57,cluster58,cluster59,cluster60,cluster61,cluster62,cluster63,cluster64,cluster65,cluster66,cluster67]

theorem count : groups.length = 68 ∧ (groups.map Prod.fst).Nodup ∧
    (groups.map (fun g => g.2.length)).sum = 512 := by decide +kernel

theorem exhaustive : ∀ X ∈ options false, ∀ Y ∈ options false, ∀ Z ∈ options false,
    ∃ g ∈ groups, sum3 X Y Z = g.1 ∧ (X,Y,Z) ∈ g.2 := by decide +kernel

theorem accurate : ∀ g ∈ groups, g.2 ≠ [] ∧ ∀ t ∈ g.2,
    t.1 ∈ options false ∧ t.2.1 ∈ options false ∧ t.2.2 ∈ options false ∧
      sum3 t.1 t.2.1 t.2.2 = g.1 := by decide +kernel

end NDCSGeneral.Q3.Eleven.Factor
