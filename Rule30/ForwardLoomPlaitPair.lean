import Rule30.ForwardLoomPlaitGates

/-! Each pair of groups has thirteen commands. The first six use
only the left raw group, the next six only the right raw group.
The final reset is fixed. On ordinary groups both write commands
are constant. The only varied commands there are the raw 3s
and the blanks around the single 0. -/
namespace Rule30.ForwardLoom.Plait
open HiddenTile.Holly (Phase data)
open HiddenTile.Ivy.Fifo (Word)

def digit (w : Word) (j : Nat) :=
  if w.length=1 then (if j=3 then w[0]? else none) else w[j]?
def command (r : Bool) (w : Word) (j : Nat) : Key :=
  match digit w j with
  | some true => .rise
  | some false => if r then .judge else .write
  | none => if j<3 then .blank else .pad

def cycle (a b : Word) : Stream := fun k =>
  if k<6 then command false a k
  else if k<12 then command true b (k-6)
  else .reset

def packet (h a b : Bool) : Stream :=
  cycle (if h && !a then Bobbin.Fifo.Depth.base else Bobbin.Fifo.Depth.liftOne a)
    (if h && !b then Bobbin.Fifo.Depth.base else Bobbin.Fifo.Depth.liftOne b)

def start (e : Bool) : Phase := if e then 3 else 6
def saved (a : Bool) : Phase := if a then 0 else 3
def contact (a high : Bool) : Phase := if high then (if a then 5 else 1) else saved a
def arc (a : Bool) : List Phase :=
  if a then [0,7,8,5] else [3,4,2,1]

theorem describe (i j k : Nat) :
    cycle (raw i k) (raw j k)=packet (decide (k=0)) (label i k) (label j k) := by
  rw [parts,parts,group,group,packet]
  simp

theorem noProbe (a b : Word) (j : Nat) : cycle a b j≠.probe := by
  have h (r : Bool) (u : Word) (k : Nat) : command r u k≠.probe := by
    unfold command
    cases digit u k with
    | none => by_cases u : k<3 <;> simp [u]
    | some q => cases q <;> cases r <;> simp
  unfold cycle
  split
  · exact h _ _ _
  split
  · exact h _ _ _
  decide

theorem advance (a : Bool) (j : Fin 3) :
    step .rise (arc a)[j.val]! = (arc a)[j.val+1]! := by
  cases a <;> decide +revert +kernel

theorem increment (a : Bool) :
    step .rise (contact a true)=(if a then 1 else 0) := by cases a <;> rfl

set_option maxHeartbeats 6000000
set_option maxRecDepth 5000
set_option Elab.async false

theorem left (h a b : Bool) :
    eval (packet h a b) 3 3=contact false (h || a) ∧
    eval (packet h a b) 3 6=saved a := by decide +revert +kernel

theorem carried (h a b : Bool) (j : Fin 4) :
    eval (packet h a b) 3 (6+j.val)=
      (if h || b then (arc a)[j.val]! else saved a) := by decide +revert +kernel

theorem atJudge (h a b : Bool) :
    eval (packet h a b) 3 9=contact a (h || b) := by decide +revert +kernel

theorem judge (a b : Bool) :
    step .judge (contact a b)=(if a==b then contact a b else 6) := by
  decide +revert +kernel

theorem outcome (h a b e : Bool) :
    eval (packet h a b) (start e) 13=start (e && (a==b)) := by decide +revert +kernel

theorem frozen (h a b : Bool) (r : Fin 14) : eval (packet h a b) 6 r.val=6 := by
  decide +revert +kernel

theorem projections (a b : Bool) :
    (data (saved a)).testBit 7=a ∧
    (data (contact a b)).testBit 7=a ∧ (data (contact a b)).testBit 4=b := by
  decide +revert +kernel

theorem digits (a : Bool) (j : Fin 4) :
    let v := data (arc a)[j.val]!
    v.testBit 7=a ∧
    2*(v.testBit 4).toNat+(v.testBit 6).toNat=j.val := by decide +revert +kernel

end Rule30.ForwardLoom.Plait
