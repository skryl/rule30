import Rule30.GridRevisitClockRailParityPhase

/-!
The live marker stores the complement of the least significant bit.
Increments and decrements update this bit and carry into or borrow
from the remaining pulse count. All eight records leave the incoming
pulse phase unchanged during idle operation.
-/
namespace Rule30.Grid.Revisit.ClockRail.Parity
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Race Growth
open Shadow.Control
open Counter (Window)
open Guard.Stable (segment)
set_option maxHeartbeats 4400000
set_option maxRecDepth 7000

def even (n : Nat) := n%2 == 0

def Op.eval : Op → Nat → Nat
  | .inc,i => i+1
  | .dec,i => i-1
  | .hold,i => i
  | .toggle,i => if even i then i+1 else i-1
  | .raiseOdd,i => if even i then i else i+2
  | .raiseEven,i => if even i then i+2 else i
  | .lowerOdd,i => if even i then i else i-2
  | .lowerEven,i => if even i then i-2 else i

def Op.ok : Op → Nat → Prop
  | .dec,i => 0<i
  | .lowerOdd,i => even i=true ∨ 2≤i
  | .lowerEven,i => even i=false ∨ 2≤i
  | _,_ => True

def value : Nat → List Op → Nat
  | i,[] => i
  | i,o::v => value (o.eval i) v

def Safe : Nat → List Op → Prop
  | _,[] => True
  | i,o::v => o.ok i ∧ Safe (o.eval i) v

def lay (o : Op) (s : Tape) := Rec.concat o.bits.testBit 905 s

def stock : List Op → Tape
  | [] => Race.tail
  | o::v => lay o (stock v)

theorem account (o : Op) (i : Nat) (h : o.ok i) :
    i/2+o.periods (even i)=o.eval i/2+43 ∧
    o.marker (even i)=even (o.eval i) := by
  cases o <;> rcases (show i%2=0 ∨ i%2=1 by omega) with f|f <;>
    simp [Op.periods,Op.eval,Op.ok,Op.marker,even,f] at h ⊢ <;> omega

theorem enough (o : Op) (i : Nat) : o.eval i≤i+2 := by
  cases o <;> cases h : even i <;> simp [Op.eval,h] <;> omega

theorem locked (v : List Op) : Repeat.unscan pulse (stock v)=stock v := by
  induction v with
  | nil => exact Machine.stable
  | cons o v ih => rw [stock,lay,Guard.Stable.preserve (stable o),ih]

theorem tail (v : List Op) :
    drop (Repeat.unscan (pulse.take 4) (stock v)) (905*v.length)=idle 11 := by
  induction v with
  | nil =>
    rw [List.length_nil,Nat.mul_zero,stock,material 4 (by decide)]
    funext i
    rw [drop,Nat.zero_add]
  | cons o v ih =>
    rw [stock,lay,Guard.Stable.unpack (Guard.Stable.part (stable o) 4),
      List.length_cons,Nat.mul_succ,Nat.add_comm,Rec.split,Rec.tail,ih]

theorem safe_append (i : Nat) (v w : List Op) :
    Safe i (v++w) ↔ Safe i v ∧ Safe (value i v) w := by
  induction v generalizing i with
  | nil => simp [value,Safe]
  | cons o v ih => rw [List.cons_append,Safe,ih,Safe,value,and_assoc]

theorem value_append (i : Nat) (v w : List Op) :
    value i (v++w)=value (value i v) w := by
  induction v generalizing i with
  | nil => rfl
  | cons o v ih => rw [List.cons_append,value,value,ih]

theorem short (i : Nat) (v : List Op) : value i v≤i+2*v.length := by
  induction v generalizing i with
  | nil => simp [value]
  | cons o v ih =>
    have a := enough o i
    have b := ih (o.eval i)
    rw [value,List.length_cons]
    omega

end Rule30.Grid.Revisit.ClockRail.Parity
