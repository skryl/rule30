import Rule30.GridRevisitVisitQuadPulseBeatMeetEchoKeep
import Rule30.BobbinLogicTailBoundaryPulsePost

/-! The very same plate also permits an earlier readout. At tick 408
the outgoing count still has its original value. This permits a second
stationary read, far enough west for the entire preceding waveform to
be compared against the infinite clock. -/
namespace Rule30.Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle.Meet.Lane.Echo
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open Three (western)
open Ruler (frame)
open Twin.Stage
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000
set_option Elab.async false

namespace Post
variable {x : Row} {w i t m j : Nat}

theorem keep (a : At x w i) : At (frame x 408) (w+632) i := by
  have g := Keep.read a.space a.stored (a.tape.trans Keep.loaded)
  exact ⟨by omega,g.2.1,g.2.2⟩

def station : Int := -764
def sampleTime (j : Nat) := start j+1444

theorem observed (l : j≤m) :
    Rule30.run (input m) (sampleTime j) station=decide (j<m) := by
  have g := Echo.report (keep (keep (keep (visited l)))).stage
  simp only [←Ruler.add] at g
  rw [show start j+408+408+408+216+4=sampleTime j by unfold sampleTime;omega] at g
  rw [Ruler.frame] at g
  rw [show 2-↑(36+start j+632+632+632+278:Nat)+↑(sampleTime j)=
       station by unfold station sampleTime;omega,
    show decide (0<14*(m-j))=decide (j<m) by simp;omega] at g
  exact g

end Post
end Rule30.Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle.Meet.Lane.Echo
