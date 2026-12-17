import Rule30.TrackForkFlow

/-! Two copies of a live extension lane, separated by three blank
cells. A test may suppress either of the two optional copies, at
one of three distinct physical boundaries. -/
namespace Rule30.TrackCrossed
open TrackBrake (iterate)
set_option Elab.async false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

abbrev Mode := Fin 5
def letter (a : Mode) := decide (a.val≠0)
def extra (a : Mode) := decide (a.val=1)
def ordinary (a : Bool) : Mode := if a then 1 else 0

def west : Nat :=
  0x3edd38a5cc69d686949f01e344875d4b543f585b8771814a9e10adf1f4b8dcda7748529d00293e2f90ac

def lead (a : Bool) := west ||| (a.toNat <<< 790)
def patch (a b : Bool) := lead a ||| (lead b <<< 833)
def cut (a b : Mode) (j z : Nat) :=
  (if a.val=j then 2^z else 0) ||| (if b.val=j then 2^(z+833) else 0)

def atY (a b : Mode) :=
  iterate (patch (letter a) (letter b)) 239 ^^^ cut a b 2 801
def atX (a b : Mode) := iterate (atY a b) 20 ^^^ cut a b 3 822
def stored (a b : Mode) := iterate (atX a b) 25 ^^^ cut a b 4 872
def last (a b : Mode) := iterate (stored a b) 868

def fields (u z : Nat) : TrackFork.Pins :=
  (u.testBit (z+3),u.testBit (z+31),u.testBit (z+39),u.testBit (z+11),u.testBit (z+32))

def genY (a : Mode) : TrackFork.Pins :=
  (letter a,false,letter a,letter a && decide (a.val≠2),false)
def genX (a : Mode) : TrackFork.Pins :=
  (letter a,letter a,false,false,extra a || decide (a.val=4))
def genStored (a : Mode) := (!letter a,letter a,false,extra a)
def genLast (a b : Mode) :=
  (!letter a,letter a,extra a && !letter b,letter b && (extra a || extra b))

def tags (u z : Nat) :=
  (u.testBit (z+21),u.testBit (z+22),u.testBit (z+81),u.testBit (z+82))
def pair (u : Nat) :=
  (u.testBit 1530,u.testBit 1742,u.testBit 2251,u.testBit 2463)

theorem generated (a b : Mode) :
    fields (atY a b) 790=genY a ∧ fields (atY a b) 1623=genY b ∧
    fields (atX a b) 790=genX a ∧ fields (atX a b) 1623=genX b ∧
    tags (stored a b) 790=genStored a ∧ tags (stored a b) 1623=genStored b := by
  decide +revert +kernel

theorem joint (a b : Mode) : pair (last a b)=genLast a b := by
  decide +revert +kernel

end Rule30.TrackCrossed
