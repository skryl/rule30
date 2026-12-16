import Rule30.MovingReelMintControl

/-! Three states on one common physical controller. Busy and ready
both issue 1100. One separately generated Rule 110 cell decides
whether that same packet will arm the alarm. -/
namespace Rule30.MovingReel
open CyclicScan ForwardLoom.Braid
open Routing (Op)
open Routing.Op (LeftEq Pins readied preserve)
open Packet (Has)

inductive Retry where
  | busy
  | ready
  | quiet
  deriving DecidableEq, Repr

def Retry.next : Retry → Retry
  | .busy => .ready
  | .ready => .busy
  | .quiet => .quiet

def Retry.initial (v : Bool) := if v then Retry.quiet else Retry.busy

def Retry.input : Retry → Register
  | .busy => showBit false
  | .ready => save false
  | .quiet => save true

def Retry.readout : Retry → Register
  | .busy => ⟨false,true,false⟩
  | .ready => showBit false
  | .quiet => save false

def Retry.pulse (i : Retry) := if i=.quiet then 6 else 3
def Retry.output (i : Retry) := i.input.answer.toNat+2*i.pulse
def Retry.flip (i : Retry) := i.output ^^^ 2
def Retry.table (z : Twin.Bits) : Twin.Bits := (z.2,z.1)

def Retry.send : Op := ⟨13,19,254439,12⟩
def Retry.gate : Op := ⟨4,6,10,4⟩
def Retry.load (x : Row) := Retry.send.load (Retry.gate.load x)

theorem Retry.first (v : Bool) : (Retry.initial v).input=showBit v := by decide +revert

theorem Retry.returns (i : Retry) : i.readout.advance Retry.table=i.next.input := by
  cases i <;> decide +kernel

theorem Retry.active (i : Retry) : (i.readout.advance Retry.table).a=true ↔ i=.ready := by
  cases i <;> decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 12000000 in
theorem Retry.sendSafe : Retry.send.Safe := Twin.protectedOp (by decide) (by decide) (by decide +kernel)
theorem Retry.gateSafe : Retry.gate.Safe := ⟨by decide,by decide,by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 7000000 in
theorem Retry.sends (i : Retry) :
    ∀j : Fin 512,Relay.test Retry.send 3 5 (pins i.input.a i.input.b i.input.c)
      i.output j.val=true := by
  apply Twin.tested (k:=9) (by decide)
  cases i <;> decide +kernel

theorem Retry.receives (i : Retry) :
    ∀j : Fin 1,Relay.test Retry.gate 5 3 i.output
      (pins i.readout.a i.readout.b i.readout.c) j.val=true := by cases i <;> decide +kernel

theorem Retry.lost (i : Retry) (l : i≠.quiet) :
    ∀j : Fin 1,Relay.test Retry.gate 5 3 i.flip 6 j.val=true := by
  cases i with
  | quiet => exact False.elim (l rfl)
  | _ => decide +kernel

variable {i : Retry} {x y : Row} {n : Nat}

def Dispatch (x y : Row) (i : Retry) :=
  LeftEq x (Retry.load y) ∧ i.input.placed x

def Arrival (x y : Row) (i : Retry) :=
  LeftEq x (Retry.gate.load y) ∧ Has x 0 5 i.output

theorem Retry.loadSame (h : Pins x n y) : Pins (Retry.load x) (25+n) (Retry.load y) := by
  have a := preserve Retry.sendSafe (preserve Retry.gateSafe h)
  rwa [show Retry.send.width=19 by rfl,show Retry.gate.width=6 by rfl,
    show 19+(6+n)=25+n by omega] at a

theorem Dispatch.sent (g : Dispatch x y i) : Arrival (Twin.after x 13 (-6)) y i := by
  obtain ⟨q,w⟩ := readied (y:=Retry.gate.load y) Retry.sendSafe g.1
  have a := Relay.act (k:=9) q g.2 (by decide) i.sends
  rw [Twin.turn Retry.send x (-6) (by decide)] at w a
  exact ⟨w,a⟩

theorem Arrival.taken (g : Arrival x y i) :
    LeftEq (Twin.after x 4 (-2)) y ∧ i.readout.placed (Twin.after x 4 (-2)) := by
  obtain ⟨q,w⟩ := readied Retry.gateSafe g.1
  have a := Relay.act (k:=0) q g.2 (by decide) i.receives
  rw [Twin.turn Retry.gate x (-2) (by decide)] at w a
  exact ⟨w,a⟩

end Rule30.MovingReel
