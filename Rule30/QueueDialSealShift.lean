import Rule30.QueueDialSealClock

/-! The fixed detector sees every tick of the delay. A delayed trace extends across the seam without adding a report. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Seal
open Pulse (Word)
open Fast (Clock raw shape)
open Ruler (frame)
open Flare (bit Base same)
open Flare.Focus.Path (state live plus successor)
open Binary (age parse Move elapsed)
open Flare.Mill (trace double splice)
open Flare.Mill.Socket (Hit Quiet)
set_option maxRecDepth 4096

namespace Layout
variable (q : Layout)

def join (g : Nat → Bool) := splice (trace q.board 2) g q.delay

theorem direct : q.join (trace q.stage 2)=trace q.board 2 := by
  funext t
  rw [join,splice]
  split
  · rfl
  rw [trace,stage,←run_add,Nat.add_sub_of_le (by omega),trace]

theorem phase (t : Nat) :
    Flare.Mill.Socket.clock (q.delay+t)=Flare.Mill.Socket.clock t := by
  rw [show q.delay+t=11*(13*q.n)+t by unfold delay;omega]
  exact Flare.Mill.Socket.cycle _ _

theorem before {g : Nat → Bool} {D : Nat} (h : ∀i<D,g i=Flare.Mill.Socket.clock i)
    (t : Nat) (l : t<q.delay+D) : q.join g t=Flare.Mill.Socket.clock t := by
  rw [join,splice]
  split
  · exact q.early _ (by omega)
  rw [h _ (by omega),←q.phase (t-q.delay),Nat.add_sub_of_le (by omega)]

theorem joinHit {g : Nat → Bool} {D : Nat} (h : Hit g D) : Hit (q.join g) (q.delay+D) := by
  have z := h.2.2.2.1
  refine ⟨q.before h.1,?_,?_,by omega,?_⟩
  · rw [join,splice,if_neg (by omega),Nat.add_sub_cancel_left,h.2.1]
  · rw [q.phase,h.2.2.1]
  rw [show q.delay+D-1=q.delay+(D-1) by omega,q.phase,h.2.2.2.2]

theorem joinQuiet {g : Nat → Bool} (h : Quiet g) : Quiet (q.join g) :=
  fun t => q.before (D:=t+1) (fun i _ => h i) _ (by omega)

theorem shiftHit {D : Nat} (h : Hit (trace q.stage 2) D) :
    Hit (trace q.board 2) (q.delay+D) := by
  rw [←q.direct];exact q.joinHit h

theorem shiftQuiet (h : Quiet (trace q.stage 2)) : Quiet (trace q.board 2) := by
  rw [←q.direct];exact q.joinQuiet h

theorem stageEq (z : Int) (l : z<q.d) : q.stage z=q.mask z :=
  q.arrive z l

end Layout

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Seal
