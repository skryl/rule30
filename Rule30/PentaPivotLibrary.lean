import Rule30.PentaPivotRun

namespace Rule30.Penta.Pivot
open Rule30.Two.Feedback Rule30.Two.Feedback.Control
open Rule30.Two.Feedback.Five (Held packet)
open Packet Stride Plan.Packed Routing Routing.Op
set_option Elab.async false
set_option maxRecDepth 4096
variable {x y : Row} {s t : Digit} {b c e : Bool} {m n a : Nat}

/-- A fixed length word for each permutation in lexicographic order.
The rank counts smaller entries to the right of each position. -/
def rank (a b c d e : Digit) :=
  24*a.val + 6*((decide (c<b)).toNat+(decide (d<b)).toNat+(decide (e<b)).toNat) +
    2*((decide (d<c)).toNat+(decide (e<c)).toNat) + (decide (e<d)).toNat

def words : List Nat := [
  1984,1440,1076,128,1024,2036,476,1132,1780,216,1728,388,
  1888,564,2010,512,1504,928,260,236,64,538,116,1568,
  1904,1816,1544,544,904,1976,2024,0,120,1408,416,960,
  480,208,1072,864,2012,1476,1664,60,108,1552,2032,1896,
  2029,1280,2000,872,1456,528,952,1592,472,520,1128,880,
  1048,1136,1776,1488,224,48,272,1912,436,1968,384,1792,
  1056,218,1760,1584,96,448,776,1980,2028,32,560,1856,
  1920,832,956,1808,2040,1972,2008,948,192,896,1120,1472,
  1744,2016,1040,944,56,768,432,536,256,1412,232,976,
  104,240,1088,524,1140,1512,1464,1588,112,1536,464,1952]

def lookup (a b c d e : Digit) : Word :=
  let w := words[rank a b c d e]!
  List.ofFn fun i : Fin 11 => w.testBit i.val

theorem width (a b c d e : Digit) : (lookup a b c d e).length=11 := by
  simp [lookup]

abbrev different (a b c d e : Digit) : Prop :=
  a≠b ∧ a≠c ∧ a≠d ∧ a≠e ∧ b≠c ∧ b≠d ∧ b≠e ∧ c≠d ∧ c≠e ∧ d≠e

set_option maxHeartbeats 12000000 in
theorem full (a b c d e : Digit) (h : different a b c d e) :
    let w := lookup a b c d e
    eval w 0=a ∧ eval w 1=b ∧ eval w 2=c ∧ eval w 3=d ∧ eval w 4=e := by
  decide +revert +kernel

end Rule30.Penta.Pivot
