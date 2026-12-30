import NDCSGeneral.Q3.FiveTargets

namespace NDCSGeneral.Q3.Three
open DP

def fast36 (t n : Nat) :=
  if 16*n ≤ t then 0 else
  if t ≤ 2*n then 12492*n-1800*t else
  max (11580*n-1344*t) (max (10416*n-1116*t) (max (7296*n-684*t) (3648*n-228*t)))

def fast45 (t n : Nat) :=
  if 16*n ≤ t then 0 else
  if t ≤ 2*n then 12752*n-2000*t else
  max (11372*n-1310*t) (max (10368*n-1080*t) (max (9200*n-920*t) (3680*n-230*t)))

def twins : List Nat → State → Nat × Nat × State
  | [], s => (0,0,s)
  | p::X, s =>
    let t := four p
    let d := 2*p-t
    let z := twins X (step lastBin d s)
    (fee lastBin 14400 d (fun j => fast36 t (2^j)) s + z.1,
     fee lastBin 16000 d (fun j => fast45 t (2^j)) s + z.2.1,z.2.2)

end NDCSGeneral.Q3.Three
