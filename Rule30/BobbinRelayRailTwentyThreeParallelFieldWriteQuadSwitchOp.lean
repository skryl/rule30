import Rule30.BobbinRelayRailTwentyThreeParallelFieldWriteQuadSwitchRelease
import Rule30.BobbinRelayRailTwentyThreeParallelFieldAlign

/-!
One short operation takes a field marker at its normal port, executes the Toffoli gate, and leaves a new field marker. The count starts and finishes at zero. No information about the incoming bit is needed to build the operation.
-/
namespace Rule30.Grid.Revisit.Visit
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open TwentyThree.ArrayBit.Parallel.Ripple (history)
open Arithmetic (Unitriangular Transform)
set_option maxHeartbeats 13000000
set_option maxRecDepth 8000
set_option Elab.async false

namespace Quad.Pulse.Switch
open Field.Link

variable {x s : Tape} {n m l w : Nat} {a t : Trace} {b c h z : Bool}

def op (b c : Bool) (s : Tape) :=
  prefixTape Select.finish (reserve 1 (Repeat.unscan (Dispatch.idle 8) (board b c s)))

theorem enter (hn : 2≤n) (f : Running x n 0 h) (p : drop x n=op b c s) :
    Future (steps x 20) (n+56) (edge h) ∧ drop (steps x 20) (n+56)=board b c s := by
  rw [op] at p
  have g : Running x (n+56) (1+2) h := elapsed (Field.Machine.Finite.idle h) hn f p
  have a := border g.delay
  have t : trace (steps x 12) (n+56) 12=stack 1 := g.pulses.split.1
  have u : drop x (n+56)=reserve 1 (Repeat.unscan (Dispatch.idle 8) (board b c s)) :=
    Field.endStock p
  rw [show 20=12+8 by decide,steps_add]
  exact ⟨a.2,by rw [Repeat.before,a.1,Repeat.before x,t,u,reserve,Repeat.packed,Repeat.packed]⟩

theorem operate (hn : 2≤n) (f : Running x n 0 h) (p : drop x n=op b c s) :
    steps x 66 (n+95)=writeC h b c ∧
    Running (steps x 164) (n+248) 0 (writeC h b c) ∧ drop (steps x 164) (n+248)=s := by
  obtain ⟨a,q⟩ := enter hn f p
  rw [show 66=20+46 by decide,show 164=20+144 by decide,steps_add,steps_add x 20 144]
  exact ⟨pin (by omega) a q,release (by omega) a q⟩

theorem trial (hn : 2≤n) (f : Running x n 0 h) (p : drop x n=op b c s) (z : Bool) :
    let y := steps (RingScan.replace (steps x 66) (n+95) z) 98
    Running y (n+248) 0 z ∧ drop y (n+248)=s := by
  obtain ⟨a,q⟩ := enter hn f p
  rw [show 66=20+46 by decide,steps_add]
  exact receive (by omega) a q z

end Quad.Pulse.Switch

end Rule30.Grid.Revisit.Visit
