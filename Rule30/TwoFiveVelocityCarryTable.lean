import Rule30.DoubleTapeBranchFixedTable

/-! Packed timing certificate for the 22 rays 179 through 200.
The intermediate states split four full passes into blocks of
16,160 ticks each. The proof evaluates every block in the kernel. -/
namespace Rule30.Two.Feedback.Five.Arrival.Carry
open Rotor.Front (evolve)
open Rotor.Front.Pair.Compass.DoubleTape.Direction (stockWord)

def raw (a b c : Bool) := 434656 + (a ^^ b).toNat+2*(!(b ^^ c)).toNat+4*(!c).toNat

def trail (v : Nat) : Nat → Nat
  | 0 => v
  | k+1 => trail (evolve (v ||| (stockWord <<< 22)) 101 &&& 4194303) k

def blocks : Bool → Bool → Bool → List Nat
  | false, false, false =>
      [435348,434975,435722,434495,435251,435128,435863,434677,
       435342,434951,435737,434466,435245,435112,435851,434664,
       435359,434961,435713,434483,435258,435123,435866,434683,
       435333,434955,435730,434478,435236,435106,435845]
  | true, false, false =>
      [435349,434974,435723,434494,435250,435129,435862,434676,
       435343,434950,435736,434467,435244,435113,435850,434665,
       435358,434960,435712,434482,435259,435122,435867,434682,
       435332,434954,435731,434479,435237,435107,435844]
  | false, true, false =>
      [435351,434972,435720,434492,435249,435131,435860,434678,
       435341,434948,435738,434465,435247,435115,435849,434666,
       435356,434963,435715,434480,435256,435120,435864,434680,
       435335,434952,435728,434476,435239,435104,435847]
  | true, true, false =>
      [435350,434973,435721,434493,435248,435130,435861,434679,
       435340,434949,435739,434464,435246,435114,435848,434667,
       435357,434962,435714,434481,435257,435121,435865,434681,
       435334,434953,435729,434477,435238,435105,435846]
  | false, false, true =>
      [435347,434968,435727,434488,435252,435133,435859,434672,
       435339,434946,435741,434469,435242,435118,435853,434671,
       435352,434967,435716,434485,435260,435126,435870,434686,
       435329,434959,435735,434472,435234,435109,435842]
  | true, false, true =>
      [435346,434969,435726,434489,435253,435132,435858,434673,
       435338,434947,435740,434468,435243,435119,435852,434670,
       435353,434966,435717,434484,435261,435127,435871,434687,
       435328,434958,435734,434473,435235,435108,435843]
  | false, true, true =>
      [435344,434971,435725,434491,435254,435134,435856,434675,
       435336,434945,435742,434470,435240,435117,435855,434669,
       435355,434965,435718,434486,435262,435125,435868,434685,
       435331,434956,435733,434474,435233,435111,435840]
  | true, true, true =>
      [435345,434970,435724,434490,435255,435135,435857,434674,
       435337,434944,435743,434471,435241,435116,435854,434668,
       435354,434964,435719,434487,435263,435124,435869,434684,
       435330,434957,435732,434475,435232,435110,435841]

theorem blocks.length (a b c : Bool) : (blocks a b c).length=31 := by decide +revert


def pack : List Nat → Nat
  | [] => 0
  | x::xs => (x &&& 4194303) ||| (pack xs <<< 224)

def repeated (v : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => v ||| (repeated v n <<< 224)

def mask := repeated 4194303 32
def upper := repeated (stockWord <<< 22) 32

def sweep (x : Nat) : Nat → Nat
  | 0 => x
  | n+1 => sweep (evolve ((x &&& mask) ||| upper) 101) n

def verify (x z : Nat) (l : List Nat) : Prop :=
  sweep (pack (x::l)) 160 &&& mask=pack (l++[z]) ∧
    (l++[z]).all (fun w => decide (w<4194304))=true

set_option Elab.async false
set_option maxRecDepth 6000
set_option maxHeartbeats 80000000

theorem cycle (a b c : Bool) :
    verify (raw a b c) (raw (a ^^ !c) b c) (blocks a b c) := by
  cases a <;> cases b <;> cases c <;> unfold verify <;> decide +kernel

end Rule30.Two.Feedback.Five.Arrival.Carry
