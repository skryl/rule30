import Rule30.WatchTravel

/-!
Programs for a signed unit update and a simultaneous independent
output bit. Row g selects the subtraction predicate, column h the
output predicate. Two actual input sites are blank in every entry.
-/
namespace Rule30.Watched.Control.Edge.Policy

open Gates (Op result)
open Store.Banks (roots)

private def entries (g : Op) : List Nat :=
  match g.val with
  | 0 => [21714,40926162,117578706,62931154,2002,949202,1160520722,10240018,
          75504594,282097234,1234,255736018,1160527954,10231122,5144530,13650]
  | 1 => [60687442,10355794,521148370,69344210,532681810,2078545746,334249554,1945900882,
          254834258,1209038418,118504274,253761362,561537618,553399122,32722,29366098]
  | 2 => [7763026,1324883794,5008338,1155163154,265974866,61498386,1056969042,77735250,
          83766866,4071250,514225746,963780818,31732562,3948370,63054034,37502802]
  | 3 => [3675218,293736466,317988690,565340370,140784466,1900297810,492839250,310640722,
          516428882,69624146,511861074,641999058,16528210,62665554,1238919762,163733842]
  | 4 => [127153234,316802066,654968018,300811474,4474834,1132594194,1122632914,145518546,
          40383570,263487314,1959014354,2097362,1172197330,3944402,119549906,17838034]
  | 5 => [300692562,266870354,494941266,494681682,1268260434,69213778,144457298,1306144722,
          1177302098,243945490,521548882,58722642,119538706,8001362,516456146,929746]
  | 6 => [500727378,58722514,243812306,564414418,4736978,1248085970,1997026322,4222930,
          18632658,1310748690,141316050,124142290,250367954,1886404818,313282514,72904658]
  | 7 => [152658,76161106,329654354,501620818,255879378,2007375954,150489426,15218514,
          130831442,2013293138,137761618,604006994,136733010,939551314,1207986770,329779282]
  | 8 => [307106898,958428242,1075991762,619851794,282605906,74991442,74474514,666925906,
          41178322,133723730,288913746,310660946,156776786,61736786,477127698,478302034]
  | 9 => [158889554,138966610,2018002130,1960980498,161751378,658006354,4489170,29654994,
          164656722,550008402,122176722,8921298,59013458,977543506,286424786,562569426]
  | 10 => [1051730,66194514,75920978,655778834,39744594,310539346,20316242,163734546,
          264926802,122577938,1022894034,7348178,32638802,979264530,320085970,151134162]
  | 11 => [3154,306717010,139619346,40120338,236457042,1135744594,1843538,1995186194,
          1952722962,946090002,996552722,142614738,1223434578,522485458,2120515282,30285778]
  | 12 => [479095122,36335826,605162514,36178130,153507794,1166166354,273567698,508456978,
          295334098,538603730,271715346,310905042,300576978,18510034,71853074,139330578]
  | 13 => [260991314,16411218,1271032402,5007954,657986130,1117416018,167668306,147614290,
          66729042,1080194066,63072850,486304338,1004169810,956988434,39479890,63863826]
  | 14 => [1341027410,132283090,238051410,133591058,70279250,63732434,662842194,320895698,
          78667858,1334868690,36724818,277770258,1043357778,1198280274,9855186,1990866]
  | _ => [9298,137919570,16254994,118496722,63051794,9717458,58731218,72905682,
          277586,79702738,1166165714,18761170,16521938,3940882,156178,302012242]

def layout (g h : Op) := (entries g)[h.val]?.getD 0

def load (g h : Op) (a b : Bool) :=
  layout g h ||| (a.toNat <<< 15) ||| (b.toNat <<< 16)

def present (x : Nat) (g h : Op) (a b : Bool) :=
  x%2^140=load g h a b

def begin (x : Nat) (u : Bool) := packed u.toNat x

def test (g h : Op) (a b : Bool) : Bool :=
  let x := load g h a b
  let u := result g a b
  let m := !u
  let z := begin x u
  let y := go 30 z
  x.testBit 15==a && x.testBit 16==b && !x.testBit 0 && x%128!=50 &&
  rises (pass x)==1 && safe 30 z && decide (y%2^(Store.Banks.width m)∈roots m) &&
    Store.Banks.payload m y==result h a b


set_option maxHeartbeats 40000000 in
set_option maxRecDepth 5000 in
private theorem check0 : ∀ h : Op, ∀ a b : Bool, test 0 h a b=true := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 5000 in
private theorem check1 : ∀ h : Op, ∀ a b : Bool, test 1 h a b=true := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 5000 in
private theorem check2 : ∀ h : Op, ∀ a b : Bool, test 2 h a b=true := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 5000 in
private theorem check3 : ∀ h : Op, ∀ a b : Bool, test 3 h a b=true := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 5000 in
private theorem check4 : ∀ h : Op, ∀ a b : Bool, test 4 h a b=true := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 5000 in
private theorem check5 : ∀ h : Op, ∀ a b : Bool, test 5 h a b=true := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 5000 in
private theorem check6 : ∀ h : Op, ∀ a b : Bool, test 6 h a b=true := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 5000 in
private theorem check7 : ∀ h : Op, ∀ a b : Bool, test 7 h a b=true := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 5000 in
private theorem check8 : ∀ h : Op, ∀ a b : Bool, test 8 h a b=true := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 5000 in
private theorem check9 : ∀ h : Op, ∀ a b : Bool, test 9 h a b=true := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 5000 in
private theorem check10 : ∀ h : Op, ∀ a b : Bool, test 10 h a b=true := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 5000 in
private theorem check11 : ∀ h : Op, ∀ a b : Bool, test 11 h a b=true := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 5000 in
private theorem check12 : ∀ h : Op, ∀ a b : Bool, test 12 h a b=true := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 5000 in
private theorem check13 : ∀ h : Op, ∀ a b : Bool, test 13 h a b=true := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 5000 in
private theorem check14 : ∀ h : Op, ∀ a b : Bool, test 14 h a b=true := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 5000 in
private theorem check15 : ∀ h : Op, ∀ a b : Bool, test 15 h a b=true := by decide +kernel

theorem checked (g h : Op) (a b : Bool) : test g h a b=true := by
  rcases g with ⟨g,hg⟩
  match g with
  | 0 => exact check0 h a b
  | 1 => exact check1 h a b
  | 2 => exact check2 h a b
  | 3 => exact check3 h a b
  | 4 => exact check4 h a b
  | 5 => exact check5 h a b
  | 6 => exact check6 h a b
  | 7 => exact check7 h a b
  | 8 => exact check8 h a b
  | 9 => exact check9 h a b
  | 10 => exact check10 h a b
  | 11 => exact check11 h a b
  | 12 => exact check12 h a b
  | 13 => exact check13 h a b
  | 14 => exact check14 h a b
  | 15 => exact check15 h a b
  | _+16 => omega

end Rule30.Watched.Control.Edge.Policy
