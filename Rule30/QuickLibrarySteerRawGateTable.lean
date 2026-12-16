import Rule30.QuickLibrarySteerCone
import Rule30.QuickLibrarySteerBack
import Rule30.FlarePinMovie

namespace Rule30.Quick.Seven.Library.Steer.RawGate
open Packet Plan.Packed
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 2048
set_option maxRecDepth 9000
open Rule30.Rotor.Front.Pair.Compass.Queue.Flare (bit)
open Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Pin (Port Fits place)
open Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Pin.Passage (Verdict)
open Rule30.Rotor.Front.Pair.Compass.Queue
open Rule30.DoubleRelay.Bobbin.Track.Quiet.Dock (west)

/-! Every binary Boolean gate with two single, unconstrained
raw operands and no constraints on the eastern continuation.
The two rays feeding the next command are independent of both. -/

abbrev Op := Fin 16

def table : List Nat := [0x29,0x3c,0x1a,0x20b,0xdd,0x8b,0xea,0x83,
  0x82,0xeb,0x8a,0xdc,0x20a,0x1b,0x3d,0x28]

def gate (o : Op) (s d : Bool) := o.val.testBit (s.toNat+2*d.toNat)
def block (o : Op) (d : Bool) := table[o.val]!+256*d.toNat
def stripe (o : Op) (s d : Bool) := block o d+1024*s.toNat

def pair (o : Op) (t : Fin 6) :=
  let v := evolve (block o false) t.val
  (v.testBit 0,v.testBit 1)

theorem data : ∀(o : Op) (s d : Bool),
    let u := stripe o s d
    (∀k : Fin 10,u.testBit k.val=(block o d).testBit k.val) ∧
    u.testBit 10=s ∧ u.testBit 8=d ∧
    (∀k : Fin 10,k.val≠8 → (block o d).testBit k.val=(block o (!d)).testBit k.val) ∧
    Cone.test 11 u 6 1=true ∧ (evolve u 6).testBit 0=gate o s d ∧
    ∀t : Fin 6,Cone.test 11 u t.val 2=true ∧
      pair o t=((evolve u t.val).testBit 0,(evolve u t.val).testBit 1) := by
  decide +kernel

end Rule30.Quick.Seven.Library.Steer.RawGate
