import Rule30.ForwardLoomBraidBell110LadderFamily

namespace Rule30.ForwardLoom.Braid.Bell110Dock.East.Link.Latch
open Rule30.HiddenTile
open Pulse110 (Phase stored)
open Bell110 (Ready lap)
open Rule30.Packet (Has agree)
open Routing.Op (LeftEq readied)
open Holly.Home (low pulse label rail)
open Rotor.Front.Pair.Compass (stock)

open Plan.Packed (pack pack_bit pack_lt join)

/-! One fixed 14-cell command has three live outcomes. The sleep state
places a different header next time and loops for all eastern inputs. -/
inductive Mode where
  | listen
  | ring
  | sleep
  deriving DecidableEq, Repr

def phase : Mode → Phase
  | .listen => .high
  | .ring => .rise
  | .sleep => .low
def label (b : Bool) : Mode := if b then .sleep else .listen
def code (v : Nat) : Mode :=
  if (0x0110011001101110:Nat).testBit v then .ring
  else if (0xa8a8a8a8a8a8a8a8:Nat).testBit v then .sleep else .listen
def bits (x : Row) := pack (fun i => x (2+↑i)) 6
def answer (x : Row) := code (bits x)
def result (b : Bool) (x : Row) := if b then Mode.sleep else answer x
def byte : Mode → Nat
  | .listen => 176
  | .ring => 48
  | .sleep => 0
def output (b : Bool) (x : Row) := if b then 128 else byte (answer x)
def signal (v : Nat) := join 1 2 2 v
def op : Routing.Op := ⟨8,14,1666,7⟩
def wire (y : Row) := op.load (Bell110.send.load y)
def cycle (y : Row) := complete (panel (wire y))
def period : Nat := 10080
def LinkState (x : Row) (m : Mode) := Ready (view x (-9)) (Bell110.stage (phase m)) ∧
    Bell110.allowed (phase m) (x (-1))
def At (x : Row) (m : Mode) (z : Row) := Prime x (phase m) z
def Ramp (x : Row) (b : Bool) (y : Row) := At x (label b) (panel (wire y))

theorem safe : op.Safe := ⟨by decide,by decide,by decide +kernel⟩

set_option maxHeartbeats 4000000 in
theorem table : ∀v : Fin 64,∀e : Fin 4,
    Relay.test op 8 8 (signal v.val) (byte (code v.val)) e.val=true := by decide +kernel

theorem muted : ∀e : Fin 4,Relay.test op 8 8 87 128 e.val=true := by decide +kernel

set_option maxHeartbeats 5000000 in
theorem dormant : ∀e : Fin 256,Relay.test Bell110.send 8 8 128 16 e.val=true := by
  decide +kernel

theorem fresh {x : Row} (g : header x) : Has x 0 8 (signal (bits x)) := by
  have h : Has x (0+↑(2:Nat)) 6 (bits x) := by
    intro i l
    rw [bits,pack_bit,decide_eq_true l,Bool.true_and]
    rfl
  exact g.append h

theorem small (x : Row) : bits x<64 := pack_lt _ _

theorem observed {x : Row} {v : Nat} (g : Has x 2 6 v) (u : v<64) :
    bits x=v := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [bits,pack_bit]
  by_cases h : i<6
  · rw [decide_eq_true h,Bool.true_and,g _ h]
  rw [decide_eq_false h,Bool.false_and,Nat.testBit_lt_two_pow
    (Nat.lt_of_lt_of_le (show v<2^6 from u) (Nat.pow_le_pow_right (by decide : 0<2) (by omega : 6≤i)))]

end Rule30.ForwardLoom.Braid.Bell110Dock.East.Link.Latch
