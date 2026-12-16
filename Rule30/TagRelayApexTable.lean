import Rule30.TagRelayApexPath
import Rule30.HiddenTileHollySixteenTack

/-! All sixteen pulse-to-lane checks. Shorter paths use ordinary
one- and three-tick packet bounds. Four paths also track a set of
admissible six-site suffixes. Neither kind constrains the input east
of the 400 known sites. -/
namespace Rule30.TagRelay.Apex
open HiddenTile
open HiddenTile.Holly.Home.Sixteen (Nibble)
open Rule30.Packet (Has)
open Rotor.Front.Pair.Compass (stock bit)
open Ruler (frame)
open Fir (view)
open Plan.Packed (join)

def shot (i : Nibble) : Nat := [
  0x451e835e332fc0db78179a1b43879c3140fed4ec338353e9e5a2014395db55d555df55d26f840a8722e0a24dee885e3ce260,
  0xbae57c65c2d27f144fe963e2bcf967c1bf251b302cfc6c8e5a3dfebcea62aa6aaa646a6d897bf579dd3f5db13377a5cb3d80,
  0x96cdaca886166ff2cb253de7efa7792670fa3f78eda8cc68f230a7e2dfeadaaadc6ad8162e654fc26b5202cec8ecad3a1300,
  0xfcbdc523cee5811c702372638c7c80477ccb1caffd28952d0a74629f035fd55f555fb2e9a428c5c57a0c5cfc2fc5e3ce260,
  0x925b36b2a21859bfcb2c94f79fbe9de499c3e8fde3b6a331a3c8c29f8b7fab6aab71ab6058b9953f09ad480b3b23b2b4e84c,
  0x88cea4169f4764baec95a09752c8612f890eb8b00c24143ce8f29232cd60d5635561e36283a526a599b2698bb0a6569d0980,
  0x4dd72be32e1693f8a27f4b1f15e7cb3e0df928d98167e36472d1eff5e7531553555323536c4bdfabcee9faed899bbd2e59ec,
  0x1f97b8a479dcb0238e046e4c718f9008ef996395ffa512a5a14e8c53e06bfaabeaabf65d348518b8af418b9f85f8bc79c4c,
  0xdb458a86bbc0c2921861d652c991ccb6c204ae4cb98ab85c796e06c9e892a8aaa882a8bf419c3593ec636fe845b9868e6f60,
  0xff93a53d6e599d00f3cfee21c105c87fdcc85a0869256bb568facdc1b2015255523552619b1deb833d4af83393e93d2e59ec,
  0x92d9b59510c2cdfe5964a7bcfdf4ef24ce1f47ef1db5198d1e4614fc5bfd5b555b8d5b02c5cca9f84d6a4059d91d95a74260,
  0xe233a905a7d1d92ebb256825d4b2184be243ae2c0309050f3a3ca48cb3583558d55878d8a0e949a9666c9a62ec2995a74260,
  0x1c467520b4fa3b25d764ad04ba9643097c4875c5806120a1e7479491966b06ab1aab0f1b141d29352ccd934c5d8532b4e84c,
  0x7e5ee291e772c08e3811b931c63e4023be658e57fe944a96853a314f81afeaafaaafd974d21462e2bd062e7e17e2f1e71300,
  0xd147a0d78ccbf036de05e686d0e1e70c503fb53b0ce0d4fa79688050e576d5755577d5749be102a1c8b828937ba2178f3898,
  0xf274a7adcb33a01e79fdc43820b90ffb990b410d24ad76ad1f59b836402a4aaa46aa4c3363bd7067a95f06727d27a5cb3d80][i.val]!

def delay (i : Nibble) : Nat := [18,24,14,27,10,0,2,20,16,3,12,21,11,13,25,22][i.val]!
def tick (i : Nibble) : Nat := [782,596,956,363,1090,1500,1418,680,804,1347,1008,599,1029,937,435,578][i.val]!
def gap (i : Nibble) : Int := [-908,-680,-1105,-440,-1266,-1736,-1642,-796,-948,-1568,-1172,-713,-1201,-1098,-525,-684][i.val]!
def extra (i : Nibble) : Nat := [88,112,67,138,50,0,10,100,84,18,60,109,57,68,129,112][i.val]!
def patch : Nat := 0xd60ac6a9250a5eb4
def west : Row := fun j => if j< -64 then stock 90 j else patch.testBit (j+64).toNat
def Trigger (x : Row) (i : Nibble) := Routing.Op.LeftEq x west ∧ Has x 0 400 (shot i)

def preamble : Nat := 0xd60ac6a9250a5eb4a8eae6a71b3c5974337852f5a547573538d9e2cba19bc297ad2a3ab9a9c6cf165d0cde14bd6951d5cd4e3678b2e866f0a5eb4a8eae6a71b3c5974337852f5a547573538d9e2cba19bc297ad2a3ab9a9c6cf165d0cde14bd6951d5cd4e3678b2e866f0a5eb4a8eae6a71b3c5974337852f5a547573538d9e2cba19bc297ad2a3ab9a9c6cf165d0cde14bd6951d5cd4e3678b2e866f0a5eb4a8eae6a71b3c5974337852f5a547573538d9e2cba19bc297ad2a3ab9a9c6cf165d0cde14bd6951d5cd4e3678b2e866f0a5eb4a8eae6a71b3c5974337852f5a547573538d9e2cba19bc297ad2a3ab9a9c6cf165d0cde14bd6951d5cd4e3678b2e866f0a5eb4a8eae6a71b3c5974337852f5a547573538d9e2cba19bc297ad2a3ab9a9c6cf165d0cde14bd6951d5cd4e3678b2e866f0a5eb4a8eae6a71b3c5974337852f5a547573538d9e2cba19bc297ad2a3ab9a9c6cf165d0cde14bd6951d5cd4e3678b2e866f0a5eb4a8eae6a71b3c5974337852f5a547573538d9e2cba19
def packed (i : Nibble) := join 1 3064 preamble (shot i)
def width (i : Nibble) : Nat := (3064+gap i+2).toNat

def tape : Nat := 0x297ad2a3ab9a9c6cf165d0cde14bd6951d5cd4e3678b2e866f0a5eb4a8eae6a71b3c5974337852f5a547573538d9e2cba19bc297ad2a3ab9a9c6cf165d0cde14bd6951d5cd4e3678b2e866f0a5eb4a8eae6a71b3c5974337852f5a547573538d9e2cba19bc297ad2a3ab9a9c6cf165d0cde14bd6951d5cd4e3678b2e866f0a5eb4a8eae6a71b3c5974337852f5a547573538d9e2cba19bc297ad2a3ab9a9c6cf165d0cde14bd6951d5cd4e3678b2e866f0a5eb4a8eae6a71b3c5974337852f5a547573538d9e2cba19bc297ad2a3ab9a9c6cf165d0cde14bd6951d5cd4e3678b2e866f0a5eb4a8eae6a71b3c5974337852f5a547573538d9e2cba19bc297ad2a3ab9a9c6cf165d0cde14bd6951d5cd4e3678b2e866f0a5eb4a8eae6a71b3c5974337852f5a547573538d9e2cba19bc297ad2a3ab9a9c6cf165d0cde14bd6951d5cd4e3678b2e866f0a5eb4a8eae6a71b3c5974337852f5a547573538d9e2cba19bc297ad2a3ab9a9c6cf165d0cde14bd6951d5cd4e3678b2e866f0a5eb4a8eae6a71b3c5974337852f5a547
def shift (i : Nibble) := ((95-3064+11*↑(90+tick i):Int)%101).toNat
def target (i : Nibble) := (tape >>> shift i) ^^^ 2^(3064+gap i).toNat

set_option maxRecDepth 40000
set_option maxHeartbeats 160000000
set_option Elab.async false

theorem low : ∀i : Fin 3064,preamble.testBit i.val=west (-3064+i.val) :=
  by decide +kernel

theorem tape_bit : ∀i : Fin 3165,tape.testBit i.val=bit i.val :=
  by decide +kernel

def Checked (i : Nibble) :=
  (∃s : String,Stride.elapsed (Stride.parse s)=tick i ∧
    Stride.checkSteps (target i) (width i) 3464 (packed i) (Stride.parse s)=true) ∨
  (∃r : Nat,Sixteen.Ending.check (width i) (target i) (tick i) 3464 (packed i)
    18446744073709551615 r=true)

private theorem route0 : Checked 0 := by
  refine .inl ⟨"33333333333333333333333333333333333333333333333333333333333333333333333333113311333313333333333333333333333333333313333313333333333331333333333333333333313133313333331333333333333133333333333333333333333333333333333333333313333333333333333133333311333333333333333333333333",?_⟩
  decide +kernel

private theorem route1 : Checked 1 := by
  refine .inl ⟨"331333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333133333333333331333333331333331133333333333331133333333133333333333333333333131133333333333333333333311333133131",?_⟩
  decide +kernel

private theorem route2 : Checked 2 := by
  refine .inl ⟨"3333333333333333333333333333333333333333333333333333333333333333333333333333113333333333333333333333133333333133333333333333333333313333333333313333333333333333333333331333333331133331333333333333333333333333333333333333333333333113333333333333333333333333333333333333333331333333333333333333333333333333333333333333333333333331",?_⟩
  decide +kernel

private theorem route3 : Checked 3 := by
  refine .inl ⟨"11333333333333333333333333333333333333333333333333333333333333333333333333313333333333333333331313333333333333333333333333133",?_⟩
  decide +kernel

private theorem route4 : Checked 4 := by
  refine .inr ⟨path4,?_⟩
  decide +kernel

private theorem route5 : Checked 5 := by
  refine .inr ⟨path5,?_⟩
  decide +kernel

private theorem route6 : Checked 6 := by
  refine .inr ⟨path6,?_⟩
  decide +kernel

private theorem route7 : Checked 7 := by
  refine .inl ⟨"1333333333333333333333333333333333333333333333333333333333333333333333113313333113333333333331333333333333333333333333333333333333333333333333331333333333333113333333333333333333333333313331333333333333333333313333333131333333331333133333",?_⟩
  decide +kernel

private theorem route8 : Checked 8 := by
  refine .inl ⟨"31333333333333333333333333333333333333333333333333333333333333333333333333133333333333333311333333333333311333333333133333313333313333333333333333333313133333333333131333333333313333313331333331313333333331333313333333333333333333333333333333333333333331333333333333333333133313331333",?_⟩
  decide +kernel

private theorem route9 : Checked 9 := by
  refine .inr ⟨path9,?_⟩
  decide +kernel

private theorem route10 : Checked 10 := by
  refine .inl ⟨"3333333333333333333333333333333333333333333333333333333333333333333333333333333333333133333333333333313333333331333333333313333333333133333333333313333133331133333333333333333333331333333333333333333333333333331331333113333333333333333313333333333333333311333333333333333333333333333333333333333333333333333333333333113333333333113333333333113333133333",?_⟩
  decide +kernel

private theorem route11 : Checked 11 := by
  refine .inl ⟨"3333333333333333333333333333333333333333333333333333333333333333333333333333333133333333133333333333333333133333333333333333333333333133333333333333333333133333333333333333333333333333333313331333333333313",?_⟩
  decide +kernel

private theorem route12 : Checked 12 := by
  refine .inl ⟨"33333333333333333333333333333333333333333333333333333333333333333333333313333333333333333333333333333333333333333333333333333333333313333333331333333333333333333333333333333131333133333333333333333333333333113333333333333333333333333333333133333333333333333333333333333333333133333333333333313333333333331333333333333333333333333311331333333333333333333",?_⟩
  decide +kernel

private theorem route13 : Checked 13 := by
  refine .inl ⟨"113333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333133333333333333333311333333113333333333333333333333331331333333333333333333133333313333333333333133333333333331333333333333313333333331331333333333331313133333333333331333333333333313333333333133333333333",?_⟩
  decide +kernel

private theorem route14 : Checked 14 := by
  refine .inl ⟨"33333333333333333333333333333333333333333333333333333333333333333333333331313333333333333313133333333333333333333333133333333333333333333313333333333",?_⟩
  decide +kernel

private theorem route15 : Checked 15 := by
  refine .inl ⟨"133333333333333333333333333333333333333333333333333333333333333333333333333333333331333333313333333333133333131333333313333333333333333333333333333333333333333333333333333333333333333333333333333331",?_⟩
  decide +kernel

theorem checked (i : Nibble) : Checked i := by
  rcases i with ⟨i,l⟩
  rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 by omega) with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact route0
  · exact route1
  · exact route2
  · exact route3
  · exact route4
  · exact route5
  · exact route6
  · exact route7
  · exact route8
  · exact route9
  · exact route10
  · exact route11
  · exact route12
  · exact route13
  · exact route14
  · exact route15

variable {x : Row} {i : Nibble}

theorem Trigger.has (h : Trigger x i) : Has x (-3064) 3464 (packed i) := by
  have a : Has x (-3064) 3064 preamble := by
    intro j l
    rw [h.1 _ (by omega)]
    exact low ⟨j,l⟩
  exact a.append h.2

theorem Trigger.prefix (h : Trigger x i) :
    Has (run x (tick i)) (-3064+↑(tick i)) (width i) (target i) := by
  rcases checked i with ⟨s,t,q⟩|⟨r,q⟩
  · have e := Stride.sound h.has q
    rwa [t] at e
  have a : Has (view x (-3064)) 0 3464 (packed i) := by
    intro j l
    simpa [view] using h.has j l
  have b := ((Sixteen.Ending.begin a).advance q).1
  intro j l
  have c := b j l
  rw [frame,Fir.view_run,view] at c
  rw [c]
  congr 1
  omega

theorem fits (i : Nibble) : tick i≤1500 ∧ -1736≤gap i ∧ gap i≤ -64 := by
  decide +revert +kernel

theorem aligned (i : Nibble) : (95+(gap i-3)+11*↑(90+tick i))%101=90 := by
  decide +revert +kernel

theorem Trigger.edge (h : Trigger x i) (j : Int) (l : j≤gap i+1) :
    frame x (tick i) j=(if j=gap i then false else stock (90+tick i) j) := by
  have b := fits i
  by_cases a : j< -3064
  · rw [if_neg (by omega),←Rotor.Front.Pair.Compass.DoubleTape.phase,frame,frame]
    apply light_cone
    intro k _ e
    rw [h.1 _ (by omega),west,if_pos (by omega)]
  let r := (j+3064).toNat
  have er : (-3064:Int)+↑r=j := by unfold r;omega
  have u := h.prefix r (by unfold width;omega)
  rw [frame,show j+↑(tick i) = -3064+↑(tick i)+↑r by omega,←u,target,
      Nat.testBit_xor,Nat.testBit_shiftRight,Nat.testBit_two_pow]
  have v := tape_bit ⟨shift i+r,by unfold shift;omega⟩
  dsimp only at v
  rw [v,bit.same (j:=95+j+11*↑(90+tick i)) (by unfold shift;omega)]
  by_cases c : j=gap i
  · have d := aligned i
    rw [if_pos c,bit.same (j:=93) (by omega)]
    have e : r=(3064+gap i).toNat := by omega
    rw [e]
    simp
    decide
  simp [c,stock,show r≠(3064+gap i).toNat by omega,show (3064+gap i).toNat≠r by omega]

end Rule30.TagRelay.Apex
