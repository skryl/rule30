import Rule30.Quad.FunnelReplay
import Rule30.Quad.ShuttleWire

/-!
Certification of the left word for three stationary visits.
The lowest 32 cells of the detector identify the phase.
-/
namespace Rule30.Quad.Funnel
open WireWord
open Motion (Tape)

def pin : Parser := fun n a => (!a.testBit (n-1),a)

private theorem pin_ok : valid (Motion.push false) 1 0 pin := by
  intro v n a _ e h i hi
  by_cases top : i=n-1
  · rw [top,Nat.sub_self,Motion.push]
    simpa [pin] using e
  rw [show n-1-i=n-1-1-i+1 by omega,Motion.push]
  exact h i (by omega)

def parseGate := bind 1 (play first) (bind 1 pin (play rest))

theorem parseGate_ok : valid gate 6 0 parseGate := by
  exact (WireWord.emit first).bind (pin_ok.bind (WireWord.emit rest) (by omega)) (by omega)

def parser := bind 28 front (bind (9*29) (steps 29)
  (bind 37 (play sensor) (bind 6 parseGate (returns 1))))

theorem validLoop : valid (load 1 0) 368 0 parser := by
  exact send.bind ((leaving 29).bind
    ((WireWord.emit sensor).bind (parseGate_ok.bind (returning 1) (by omega)) (by omega))
    (by decide)) (by omega)

def initialBits : Nat :=
  0x1216dd9dd08330f0469c6cf165d0cde14bd6951d5cd4e3678b2e866f0a5eb4a8eae6a71b3c69aeb5443f800c94c647520123184f2e054406dcff1f41bb9beb67ae8544c28e62077ccd27f659f1c12cd10f44c0e215f90dd449417eeed88bd490b0abc326c099de0ba7db608e520070c7432c132e1487e48d23090fda7839ff18bfe14fa613e9d0fa7bfa

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem check : (bind 368 parser (bind 368 parser parser) 1104 initialBits).1=true :=
  by decide +kernel

theorem known : Known (wire 1 0) 1104 initialBits := by
  have f := validLoop.bind (validLoop.bind validLoop (by decide)) (by decide)
  have z := f (v:=wire 1 0) (by decide) check (fun _ hi => by omega)
  dsimp only at z
  rwa [fixed,fixed,fixed] at z

end Rule30.Quad.Funnel
