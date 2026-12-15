import Rule30.HiddenTileMastStore

/-! Causal comparisons. Each experiment changes exactly one physical
cell. The edited history enters the permanent cold setting before
any report. These changes play no role in the ordinary evolution. -/
namespace Rule30.HiddenTile.Mast
open Rotor.Front.Pair.Compass.Queue.Flare.Retry (middle last second)

def writing (a : Bool) := 2*middle a
def site (a : Bool) := 45+second a+writing a
def reading (a : Bool) := 2*last a true
def afterWrite (a : Bool) : Nat := if a then 586 else 316
def afterRead (a : Bool) : Nat := if a then 3470 else 3508
def afterFirst (b : Bool) : Nat := if b then 1078 else 364

def Denied (x : Row) (d j n : Nat) :=
  (∀ i,i<d → ¬detector.fires (run x i)) ∧ Stored false (altered x d j) n

theorem Denied.never {x : Row} {d j n : Nat} (h : Denied x d j n) :
    ¬detector.eventually (altered x d j) := fun g => Bool.false_ne_true (h.2.eventually.mp g)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 5000 in
theorem checks : ∀ a : Bool,
    veto (seed false a true) (writing a) (site a) (afterWrite a)=true ∧
    veto (seed false a true) (reading a) 849 (afterRead a)=true ∧
    veto (seed true true a) 0 77 (afterFirst a)=true := by
  decide +kernel

theorem writer (a : Bool) :
    Denied (start false a true) (writing a) (site a) (afterWrite a) :=
  suppressed (checks a).1

theorem child (a : Bool) :
    Denied (start false a true) (reading a) 849 (afterRead a) :=
  suppressed (checks a).2.1

theorem first (b : Bool) :
    Denied (start true true b) 0 77 (afterFirst b) :=
  suppressed (checks b).2.2

theorem retryWriter :
    Denied (start true false true) (writing false) (site false) (afterWrite false) :=
  writer false

theorem retryChild :
    Denied (start true false true) (reading false) 849 (afterRead false) :=
  child false

theorem earlier (a : Bool) : writing a+afterWrite a<reading a := by
  cases a <;> decide

theorem later (a : Bool) : reading a<lock false a true := by
  cases a <;> decide

end Rule30.HiddenTile.Mast
