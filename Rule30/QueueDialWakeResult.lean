import Rule30.QueueDialWakeProbe
import Rule30.QueueDialChaseResult

/-! On the fixed five-phase compilation one unsuccessful rear sweep
is an exact external stop test. The comparison relay, moving marker
and single expanding rear timer remain outside the evolving row. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Wake
open Pulse (Word)
set_option Elab.async false
set_option maxRecDepth 3600
set_option maxHeartbeats 500000

def stoppedBy (p : CTS.Program) (w : Word) (t : Nat) :=
  ∃n s m r old,path p w n s m r old ∧ quiet p w s m old r ∧ t=clock s (m/2)+r

def halts (p : CTS.Program) (w : Word) := ∃t,stoppedBy p w t

theorem timed (p : CTS.Program) (w : Word) : halts p w ↔ alarm p w := by
  constructor
  · rintro ⟨_,n,s,m,r,old,q,g,_⟩
    exact ⟨n,s,m,r,old,q,(silence ..).mp g⟩
  rintro ⟨n,s,m,r,old,q,g⟩
  exact ⟨_,n,s,m,r,old,q,(silence ..).mpr g,rfl⟩

theorem equivalent (p : CTS.Program) (w : Word) : halts p w ↔ Chase.empty p w :=
  (timed ..).trans ((exhausts ..).trans (Chase.exhausted ..).symm)

theorem fixed (p : Two.CM.Table) (s : Two.CM.State) :
    halts Penta.Fixed.source (Penta.CM.input p s) ↔ Two.CM.Terminates p s :=
  (equivalent ..).trans (Chase.fixed p s)

namespace Bobbin
open ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Product.Tail

theorem stops (j : Nat) :
    halts ForwardLoom.Bobbin.source (exampleInput (25*j+3)) :=
  (equivalent ..).mpr (Chase.Bobbin.stops j)

theorem runs (j : Nat) :
    ¬halts ForwardLoom.Bobbin.source (exampleInput (125*j+23)) :=
  fun h => Chase.Bobbin.runs j ((equivalent ..).mp h)

end Bobbin
end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Wake
