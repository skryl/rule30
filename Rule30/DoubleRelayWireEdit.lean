import Rule30.DoubleRelayWireLoop

/-!
A single sign edit produces the opposite live bit on the same
remaining bank. The current clock, the following digits, and the
stationary receiver layout all survive.
-/
namespace Rule30.Two.Feedback.Five.Watch.Wire
open Recurrent

def changed (m : Nat) (ds : Tape) (x : Row) := toggle (run x 11) (site m ds.length-7)

variable {m : Nat} {ds : Tape} {q : Bool} {x : Row} {d : OutPort.Digit}

theorem align (m : Nat) (d : OutPort.Digit) (ds : Tape) (x : Row) :
    view m ds (run (changed m (d::ds) x) 2)=OutPort.changed (view m (d::ds) x) := by
  let s := site m (d::ds).length
  have e : changed m (d::ds) x=fun i => toggle (OutPort.close (view m (d::ds) x)) 4 (i-(s-11)) := by
    funext i
    rw [changed,toggle,toggle,OutPort.close,view,focus]
    simp only [show i-(s-11)=4 ↔ i=site m (d::ds).length-7 by unfold s;omega,
      show i-(s-11)-11+site m (d::ds).length=i by unfold s;omega]
  funext j
  rw [e,view,localRow,translate,OutPort.changed,Ruler.frame]
  congr 1
  unfold s site Window.center;rw [List.length_cons];omega

theorem At.edit (h : At m x ds q) : East (changed m ds x) (right m ds.length+11) := by
  apply (h.east.run 11).edit
  have := old _ _ h.le;omega

theorem At.force (h : At m x (d::ds) q) :
    At m (run (changed m (d::ds) x) 2) ds (!OutPort.sign d q) := by
  have l := h.le
  rw [List.length_cons] at l
  have r := h.edit.run 2
  rw [List.length_cons,show right m (ds.length+1)+11+↑(2:Nat)=right m (ds.length+1)+13 by omega,
    earlier l] at r
  refine ⟨by omega,r,?_,?_⟩
  · rw [align];exact h.live.force.1
  rw [align,h.live.force.2,h.live.next.2,h.gate]

theorem At.forcedReport (h : At m x (d::ds) q) :
    Window.Report (changed m (d::ds) x) (flow ds (!OutPort.sign d q))
      (2+13*ds.length+Window.lag (horizon m)) := by
  obtain ⟨k,b⟩ := h.force.openKey
  rw [←run_add] at k b
  rw [←b]
  apply Window.late h.edit.blank _ k
  have u := h.le;rw [List.length_cons] at u
  unfold horizon;omega

end Rule30.Two.Feedback.Five.Watch.Wire
