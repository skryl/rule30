import Rule30.PentaTollSwiftHoldKey
import Rule30.PentaTollSwiftPair

/-! Site 4 retains the same bit on all three slot boundaries.
The first turn of a later slot uses an address different from 2
and emits precisely the usual two Swift lamps. -/
namespace Rule30.Penta.Toll.Swift.Hold
open Rule30.Two.Feedback
open Chart (Pair Label)
set_option Elab.async false

def buffered : Kind → Label
  | .oneHigh | .choose => Buffer.branch.addr
  | .triple => Key.last.addr
  | _ => Buffer.dark.addr

def muted : Kind → Label → Slot
  | .oneHigh | .choose => Buffer.branch.slot
  | .triple => Key.last.slot
  | _ => Buffer.dark.slot

def entry (fresh : Bool) (m : Kind) : Label :=
  if fresh then m.first.addr else buffered m

def first (fresh : Bool) (m : Kind) : Slot :=
  if fresh then m.first.slot m.second.addr else muted m m.second.addr

theorem cold (m : Kind) (a : Pair) : entry true m a=Eye.state a.1 a.2 := m.enter a

theorem quiet (m : Kind) (a : Pair) : entry false m a≠2 := by
  rcases a with ⟨_|_,_|_⟩ <;> cases m <;> decide

theorem reads (fresh : Bool) (m : Kind) (a : Pair) :
    (Five.packet (entry fresh m a)).testBit 4=a.2 := by
  rcases a with ⟨_|_,_|_⟩ <;> cases m <;> cases fresh <;> decide

theorem carries (fresh : Bool) (m : Kind) (a : Pair) :
    Carries (first fresh m) (entry fresh m a) (m.second.addr a) := by
  cases fresh with
  | true => exact m.first.carries m.second.addr a
  | false =>
    cases m <;> first
      | exact Buffer.dark.carries _ a
      | exact Buffer.branch.carries _ a
      | exact Key.last.carries _ a

theorem lamps (fresh : Bool) (m : Kind) (a : Pair) {x y : Row}
    (h : Five.Held x ((first fresh m).load y) (entry fresh m a)) :
    run x 5 (-1)=m.first.early a ∧ run x 8 (-1)=m.first.late a := by
  cases fresh with
  | true => exact Key.lamps (k:=m.first) (d:=m.second.addr) (p:=a) h
  | false =>
    cases m with
    | skip => exact Buffer.lamps (k:=.dark) (d:=Key.idle.addr) (p:=a) h
    | oneLow => exact Buffer.lamps (k:=.dark) (d:=Key.low.addr) (p:=a) h
    | oneHigh => exact Buffer.lamps (k:=.branch) (d:=Key.idle.addr) (p:=a) h
    | choose => exact Buffer.lamps (k:=.branch) (d:=Key.low.addr) (p:=a) h
    | triple => exact Key.lamps (k:=.last) (d:=Key.last.addr) (p:=a) h
    | stop => exact Buffer.lamps (k:=.dark) (d:=Key.burst.addr) (p:=a) h

/-- The control chooses a slot's action and whether the held bit
is to be used as the logical operand on that visit. -/
structure Card where
  act : Kind
  toggle : Bool
  active : Bool

namespace Card

def mode (c : Card) := if c.active then c.act else .skip
def admit (c : Card) (a : Pair) : Pair := (a.1,c.active && a.2)
def next (c : Card) (a : Pair) := xor a.1 ((c.admit a).2 && c.toggle)
def hit (c : Card) (a : Pair) := c.act==.stop && (c.admit a).2 && !a.1

theorem output (c : Card) (a : Pair) : c.mode.bits a=c.act.bits (c.admit a) := by
  rcases c with ⟨m,t,_|_⟩
  · rcases a with ⟨_|_,_|_⟩ <;> cases m <;> rfl
  rfl

theorem alarm (c : Card) (a : Pair) :
    c.mode.second.addr a=2 ↔ c.hit a=true := by
  rw [Kind.mark]
  rcases c with ⟨m,t,_|_⟩
  · rcases a with ⟨_|_,_|_⟩ <;> cases m <;> rfl
  rfl

end Card
end Rule30.Penta.Toll.Swift.Hold
