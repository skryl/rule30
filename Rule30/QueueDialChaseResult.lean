import Rule30.QueueDialChaseEarly
import Rule30.PentaCM
import Rule30.BobbinLogicReturnCyclerTwinProductProgram

/-! The same observer has an exhaustion endpoint for the two different
five-appendant systems. In the fixed universal source, equality of the
external widths suffices. The original Bobbin table has no general
machine compiler here. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Chase
set_option Elab.async false
set_option maxRecDepth 3600
set_option maxHeartbeats 500000

theorem fixed (p : Two.CM.Table) (s : Two.CM.State) :
    empty Penta.Fixed.source (Penta.CM.input p s) ↔ Two.CM.Terminates p s :=
  (exhausted ..).trans (Penta.CM.terminates p s)

/-- One fixed compiled infinite run witnesses the failure of every
bounded truncation at the previous contact. -/
theorem clippedFailure (width m : Nat) :
    let p := Penta.Fixed.source
    let w := Penta.CM.input Two.CM.example3 ⟨0,0,0⟩
    ∃n i,contact p w n i ∧ HiddenTile.Ivy.Fifo.line p w (n+1)≠[] ∧
      ∀k,0<k → k≤m → early p w n i width k := by
  exact misleading _ _ (fun g =>
    (Nat.lt_irrefl 0) ((Two.CM.example3_result 0 0).mp ((fixed ..).mp g))) _ _

namespace Bobbin
open ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Product.Tail
open ForwardLoom.Bobbin.Fifo.Return.Calls.Tail

theorem selected {ds : List Table} {n x t : Nat} {i : Trio.Site}
    (h : Runs ds n (5*x+Trio.digit i) t) (a : Trio.Site → Bool) :
    empty ForwardLoom.Bobbin.source (input (terminal a) ds n) ↔ a i=true :=
  (exhausted ..).trans (halts h a)

theorem stops (j : Nat) : empty ForwardLoom.Bobbin.source (exampleInput (25*j+3)) :=
  (exhausted ..).mpr (drainsFamily j)

theorem runs (j : Nat) : ¬empty ForwardLoom.Bobbin.source (exampleInput (125*j+23)) :=
  fun h => liveFamily j ((exhausted ..).mp h)

end Bobbin
end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Chase
