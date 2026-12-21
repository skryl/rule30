import Rule30.LampStopCarrier29RimQuarterDuetBoard

/-! One edit to the flag changes an addition, leaves the following pair equal, then changes a later addition again. -/
namespace Rule30.LampStop.Carrier29.Rim
open RingScan Carry
open Ruler (frame)
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel
open Grid.Revisit.Visit
open Quad.Pulse.Beat.Toggle (trit Shows)
open Quad.Pulse.Beat.Toggle.Meet

set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 110000000
set_option exponentiation.threshold 2048

namespace Adjust.Quarter.Duet

variable {x : Row} {n : Nat} {b : Bool} {s : State}

def prelude := detail.take 2
def remaining := detail.drop 2

theorem Ready.post (h : Ready x n b true 0 s) :
    Ready (frame x 12) n b true 12 (execute s prelude) := by
  exact h.play (v:=prelude) (split (v:=remaining) (detailed b)).1

/-- At relative times 9, 12, 28, 32 from the editable point. -/
structure Effect (x : Row) (n : Nat) (s : State) : Prop where
  added : read (frame x 9) n=s.step false 0 1 true
  kept : read (frame x 12) n=s.step false 2 0 true
  again : read (frame x 28) n=s.step false 3 2 false
  last : read (frame x 32) n=s.step false 3 0 false

theorem Ready.effect (h : Ready x n b true 12 s) : Effect x n s := by
  have a : valid b true 12 remaining=true :=
    (split (u:=prelude) (v:=remaining) (detailed b)).2
  have seen (i : Nat) :
      read (frame x (ticks 0 (remaining.take i))) n=execute s (remaining.take i) :=
    h.prefix (v:=remaining.drop i) (by rw [List.take_append_drop];exact a)
  have f : ∀d : Bool,∀p : Fin 4,
      let z : State := ⟨d,p⟩
      execute z (remaining.take 2)=z.step false 2 0 true ∧
      execute z (remaining.take 4)=z.step false 3 2 false ∧
      execute z (remaining.take 5)=z.step false 3 0 false := by decide +kernel
  have e := f s.high s.pair
  exact ⟨seen 1,(seen 2).trans e.1,(seen 4).trans e.2.1,(seen 5).trans e.2.2⟩

def dataAt (x : Row) (n t : Nat) := (read (frame x t) n).pair

theorem Ready.reappears (h : Ready x n b true 12 s) :
    let y := Register.flip x n
    dataAt y n 9≠dataAt x n 9 ∧
    dataAt y n 12=dataAt x n 12 ∧
    dataAt y n 28=dataAt x n 28+2 ∧
    dataAt y n 32=dataAt x n 32 := by
  have a := h.effect
  have c := h.switch.effect
  dsimp only [dataAt]
  rw [c.added,a.added,c.kept,a.kept,c.again,a.again,c.last,a.last]
  clear a c h
  cases s with
  | mk d p => cases d <;> revert p <;> decide +kernel

end Adjust.Quarter.Duet
end Rule30.LampStop.Carrier29.Rim
