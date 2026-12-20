import Rule30.LampStopEchoRepeat

/-!
A single pair of periodic exteriors for the never-arriving branch
and every possible finite pulse count. At most seven complete
pulses are removed from a rounded-up source in the installer.
No time or distance parameter enters the stationary test.
-/
namespace Rule30.Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle.Meet.Lane.Echo.Stop
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open Three (western)
open Ruler (frame)
open Twin.Stage
set_option maxHeartbeats 4600000
set_option maxRecDepth 8000
set_option Elab.async false

def size (B : Nat) := (B+7)/8
def skip (B : Nat) := 8*size B-B
def ready (B : Nat) := frame (Echo.input (size B)) (12*skip B)
def row : Option Nat → Row
  | none => Post.forever
  | some B => ready B
def limit : Option Nat → Nat
  | none => 20
  | some B => Loop.shift (size B)

theorem installed (B : Nat) : Armed (ready B) 36 B := by
  have h : Armed (Echo.input (size B)) 36 (8*size B) := by
    have a := Loop.ready (size B) stock
    exact ⟨a.space,a.live,a.payload⟩
  have q := wait h (i:=skip B) (by unfold skip;omega)
  rw [show 8*size B-skip B=B by unfold skip size;omega] at q
  exact q

theorem west (m : Option Nat) (k : Nat) : row m (-↑(36+k:Nat))=stock k := by
  cases m with
  | none => exact Post.commonWest none k
  | some B => exact congrFun (installed B).2.2 k

theorem east (m : Option Nat) (i : Int) (l : ↑(limit m)<i) : row m i=Three.wind 4 i := by
  cases m with
  | none => exact Post.commonEast none _ l
  | some B =>
    rw [limit] at l
    have q : Three.East (Loop.origin (size B) stock) 4 := (Toggle.installed _).1
    rw [row,ready,Echo.input,Loop.look,Toggle.periodic q _ _ (by omega)]
    unfold Three.wind Three.phaseBit
    rw [show (i-↑(Loop.shift (size B))-1).toNat%20=(i-1).toNat%20 by unfold Loop.shift at *;omega]

theorem exact (m : Option Nat) :
    (∃t,Fires (Rule30.run (row m) t) (-795)) ↔ m.isSome=true := by
  cases m with
  | none =>
    constructor
    · rintro ⟨t,h⟩
      exact False.elim (forever _ _ h)
    intro h
    contradiction
  | some B => exact ⟨fun _=>rfl,fun _=>rings (installed B) _⟩

theorem delayed (B : Nat) :
    (∀t,t<start B → ¬Fires (Rule30.run (ready B) t) (-795)) ∧
    (∃t,start B+1440≤t ∧ t≤start B+2887 ∧ Fires (Rule30.run (ready B) t) (-795)) ∧
    (∀t,∃s,t≤s ∧ Fires (Rule30.run (ready B) s) (-795)) :=
  by
    have h := window (installed B)
    rw [show place 36=(-795:Int) by decide] at h
    exact ⟨fun _ l=>absent (installed B) l (by decide),h,often (installed B) (-795)⟩

end Rule30.Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle.Meet.Lane.Echo.Stop
