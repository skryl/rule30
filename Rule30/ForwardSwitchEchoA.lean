import Rule30.ForwardSwitchPlans

/-!
An additional transfer reads B alone into one of D and E. At the
input of this transfer B agrees with the loaded B, up to a fixed
complement. This allows the preceding B write to be used again on
every return, including returns that select C first.
-/
namespace Rule30.ForwardSwitch
open ForwardReach

structure Echo where
  source : Nat
  target : Nat
  swap : Bool
  sign : Bool
  deriving DecidableEq, Repr

def echo (p : Fin 32) (a : Bool) : Echo :=
  match p.val,a with
  | 0,false => ⟨409,1017,false,false⟩
  | 0,true => ⟨316,996,true,false⟩
  | 1,false => ⟨1383,1475,false,false⟩
  | 1,true => ⟨1019,1831,true,false⟩
  | 2,false => ⟨1739,1895,true,false⟩
  | 2,true => ⟨1090,1326,true,false⟩
  | 3,false => ⟨797,1201,true,false⟩
  | 3,true => ⟨486,950,false,true⟩
  | 4,false => ⟨723,795,true,false⟩
  | 4,true => ⟨555,2039,true,false⟩
  | 5,false => ⟨1246,1674,true,false⟩
  | 5,true => ⟨448,796,false,false⟩
  | 6,false => ⟨1905,2101,true,true⟩
  | 6,true => ⟨1009,1233,false,false⟩
  | 7,false => ⟨1050,2034,true,false⟩
  | 7,true => ⟨1604,1856,true,false⟩
  | 8,false => ⟨112,688,true,true⟩
  | 8,true => ⟨690,1710,true,false⟩
  | 9,false => ⟨1744,2068,true,true⟩
  | 9,true => ⟨503,1463,false,true⟩
  | 10,false => ⟨405,1193,false,false⟩
  | 10,true => ⟨1652,1928,true,true⟩
  | 11,false => ⟨1034,1258,false,false⟩
  | 11,true => ⟨10,278,true,false⟩
  | 12,false => ⟨628,1168,false,false⟩
  | 12,true => ⟨1144,1408,true,false⟩
  | 13,false => ⟨426,954,false,false⟩
  | 13,true => ⟨254,1246,false,false⟩
  | 14,false => ⟨357,1273,false,false⟩
  | 14,true => ⟨1695,1755,true,true⟩
  | 15,false => ⟨184,1092,true,false⟩
  | 15,true => ⟨427,607,true,false⟩
  | 16,false => ⟨647,1707,false,true⟩
  | 16,true => ⟨291,559,true,false⟩
  | 17,false => ⟨1034,1230,true,false⟩
  | 17,true => ⟨2005,2125,true,false⟩
  | 18,false => ⟨1178,1602,false,true⟩
  | 18,true => ⟨411,1903,false,false⟩
  | 19,false => ⟨234,470,true,false⟩
  | 19,true => ⟨498,614,false,false⟩
  | 20,false => ⟨264,1384,false,false⟩
  | 20,true => ⟨67,767,false,false⟩
  | 21,false => ⟨1492,1724,true,false⟩
  | 21,true => ⟨666,1390,true,false⟩
  | 22,false => ⟨72,952,false,false⟩
  | 22,true => ⟨513,1593,true,false⟩
  | 23,false => ⟨1273,1541,true,true⟩
  | 23,true => ⟨563,767,false,false⟩
  | 24,false => ⟨623,679,true,false⟩
  | 24,true => ⟨666,1098,false,false⟩
  | 25,false => ⟨949,1461,true,false⟩
  | 25,true => ⟨257,389,true,false⟩
  | 26,false => ⟨1087,1751,false,false⟩
  | 26,true => ⟨713,1365,false,false⟩
  | 27,false => ⟨241,705,true,false⟩
  | 27,true => ⟨857,1497,true,false⟩
  | 28,false => ⟨487,1823,false,false⟩
  | 28,true => ⟨200,776,false,false⟩
  | 29,false => ⟨1294,1466,true,false⟩
  | 29,true => ⟨384,1676,false,false⟩
  | 30,false => ⟨389,497,false,false⟩
  | 30,true => ⟨702,1234,false,false⟩
  | _,false => ⟨110,466,true,false⟩
  | _,true => ⟨131,419,false,false⟩

def EchoCorrect (p : Fin 32) (a : Bool) :=
  let e := echo p a
  e.source<e.target ∧ e.target≤2128 ∧
    ∀ x j,
    let f := observe p x j
    let r := f e.source
    let l := f (table p a).load
    r.raw.b=(l.raw.b ^^ e.sign) ∧
    (f e.target).targets=r.targets.toggle (r.raw.b ^^ e.swap)

set_option maxHeartbeats 40000000
set_option maxRecDepth 30000

theorem echo0 : ∀ a, EchoCorrect 0 a := by unfold EchoCorrect; decide +kernel
theorem echo1 : ∀ a, EchoCorrect 1 a := by unfold EchoCorrect; decide +kernel
theorem echo2 : ∀ a, EchoCorrect 2 a := by unfold EchoCorrect; decide +kernel
theorem echo3 : ∀ a, EchoCorrect 3 a := by unfold EchoCorrect; decide +kernel
theorem echo4 : ∀ a, EchoCorrect 4 a := by unfold EchoCorrect; decide +kernel
theorem echo5 : ∀ a, EchoCorrect 5 a := by unfold EchoCorrect; decide +kernel
theorem echo6 : ∀ a, EchoCorrect 6 a := by unfold EchoCorrect; decide +kernel
theorem echo7 : ∀ a, EchoCorrect 7 a := by unfold EchoCorrect; decide +kernel

end Rule30.ForwardSwitch
