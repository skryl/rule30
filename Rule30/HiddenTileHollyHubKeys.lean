import Rule30.HiddenTileHollyDetector

/-! A 229-command routing stage and a 552-command permutation.
Together with eleven raw commands these fit in the ordinary 792
command return interval, preserving the original alarm geometry. -/
namespace Rule30.HiddenTile.Holly.Home.Hub

structure Op where
  carry : Bool
  mask : Bool
  deriving DecidableEq

def live (i : Value) := decide (i=0)
def item (o : Op) (i : Value) := o.mask ^^ (o.carry && live i)
def first (i : Value) := !i.val.testBit 2
def second (i : Value) := i.val.testBit 1
def third (i : Value) := i.val.testBit 0
def shift (i : Value) (b : Bool) : Value :=
  ⟨4*(!second i).toNat+2*(third i).toNat+b.toNat,by
    have u (v : Bool) : v.toNat≤1 := by cases v <;> decide
    have := u (!second i)
    have := u (third i)
    have := u b
    omega⟩
def next (o : Op) (i : Value) := shift i (item o i)

def keys (s : String) : Code :=
  s.toList.map fun c => if c='1' then 1 else if c='2' then 2 else 0

def dry := keys "000000000000000000000000000000000000000000000000000000000000000000000000002222000100100200010010022200000001202102000002000100100100000100220001001000000"
def wet := keys "000000001002000000100000000222000100200000010020000000000002222000100000100200022000100220000000020110000022000100222220001000001000000"
def afterGate := keys "0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000010000000000000010000010000010000010000010000000000010010010010020001000000"
def beforeGate (c : Bool) := if c then wet else dry

def routeIn (c : Bool) (i : Value) : Phase :=
  [if c then 6 else 1,8,4,5,1,8,4,5][i.val]!
def routeOut (i : Value) (b : Bool) : Phase :=
  [5,7,3,2,6,1,8,4][2*(i.val%4)+b.toNat]!

set_option maxRecDepth 10000
set_option maxHeartbeats 20000000

theorem firstNext (i : Value) (b : Bool) :
    first (shift i b)=second i ∧ second (shift i b)=third i ∧ third (shift i b)=b := by
  decide +revert +kernel

theorem live_iff (i : Value) :
    live i=(first i && !second i && !third i) := by decide +revert +kernel

theorem beforeCost (c : Bool) : cost (beforeGate c)=229 := by decide +revert +kernel
theorem afterCost : cost afterGate=552 := by decide +kernel

theorem beforeAction (c : Bool) (i : Value) :
    apply (beforeGate c) (entry (arrive (label i)))=routeIn c i := by
  decide +revert +kernel

theorem afterAction (i : Value) (b : Bool) :
    apply afterGate (routeOut i b)=entry (shift i b) := by decide +revert +kernel

end Rule30.HiddenTile.Holly.Home.Hub
