import Rule30.QuickLibrarySteerRawGatePenta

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

/-! The worked example computes the identity through three
separate physical gates. A diagnostic at the first generated
register exchanges the two possible clock verdicts. -/

def demo : List Cmd := [⟨8,true⟩,⟨6,true⟩,⟨6,true⟩]
def test : List Action :=
  [⟨⟨8,true⟩,true,false⟩,⟨⟨6,true⟩,false,false⟩,⟨⟨6,true⟩,false,false⟩]

theorem intact (p b : Bool) :
    Verdict (fun u => run (sender p b demo) u 2) (!Penta.Switch.output p b) 462655 := by
  have h := series p b demo
  rw [show eval demo (!Penta.Switch.output p b)=(!Penta.Switch.output p b) by
      cases Penta.Switch.output p b <;> rfl,
      show Flare.Pin.due (finish 7090 demo.length)=462655 by decide +kernel] at h
  exact h

theorem toggle (p b : Bool) :
    Verdict (record (sender p b demo) 7090 227787 test) (Penta.Switch.output p b) 462655 := by
  have h := intervention p b test
  rw [show actual test (!Penta.Switch.output p b)=Penta.Switch.output p b by
      cases Penta.Switch.output p b <;> rfl,
      show start 7090 test.length=227787 by decide +kernel,
      show Flare.Pin.due (finish 7090 test.length)=462655 by decide +kernel] at h
  exact h

theorem decision (p b : Bool) :
    Flare.Column.detects (sender p b demo) ↔ Halts CTS.next CTS.halted (Penta.Switch.initial p b) := by
  rw [Penta.Switch.halts,←Bool.not_eq_true']
  exact (intact p b).detects

end Rule30.Quick.Seven.Library.Steer.RawGate
