import Rule30.BobbinRelayRailTwinStageTurnGatedWestEightLogicPins

/-!
A second six-command cycle carries the NAND answer back to the
selector of the next multiplexer. Only command five changes from
the cycling examples in LogicVisit. All words use one fixed west.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Logic.Return
open Plan.Packed
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 6600000

def code (i : Fin 6) := if i=4 then three else Clock.code i
def row := Loop.row code
def tape (w t : Nat) := compute (Loop.trace (Loop.ring code) 0 t) w
def pin (w t i : Nat) := Rule30.run (row w) (8*t) (0-↑t+↑i)
def result (w : Nat) := transfer six (selected w)
def back (x : Nat) := transfer Clock.five (transfer three x)
def again (x : Nat) := prepare (back x)

theorem field (w t i : Nat) : pin w t i=(tape w t).testBit i :=
  (Loop.schedule code w t).2.1 i

theorem step (w k : Nat) (i : Fin 6) :
    tape w (6*k+i.val+1)=transfer (code i) (tape w (6*k+i.val)) := by
  rw [tape,Loop.trace,Loop.compute_end,Loop.address,Clock.position]
  rfl

theorem before (w k : Nat) :
    tape w (6*k+2)=prepare (tape w (6*k)) ∧
    tape w (6*k+3)=selected (tape w (6*k)) ∧
    tape w (6*k+4)=result (tape w (6*k)) := by
  have f : tape w (6*k+2)=prepare (tape w (6*k)) := by
    rw [show tape w (6*k+2)=transfer four (tape w (6*k+1)) from step w k 1,
      show tape w (6*k+1)=transfer three (tape w (6*k)) from step w k 0]
    rfl
  have g : tape w (6*k+3)=selected (tape w (6*k)) := by
    rw [show tape w (6*k+3)=transfer six (tape w (6*k+2)) from step w k 2,f]
    rfl
  exact ⟨f,g,(step w k 3).trans (congrArg (transfer six) g)⟩

theorem next (w k : Nat) : tape w (6*(k+1))=back (tape w (6*k+4)) := by
  rw [Nat.mul_succ,show tape w (6*k+6)=transfer Clock.five (tape w (6*k+5)) from step w k 5,
    show tape w (6*k+5)=transfer three (tape w (6*k+4)) from step w k 4]
  rfl

theorem incoming (w k : Nat) : tape w (6*(k+1)+2)=again (tape w (6*k+4)) := by
  rw [(before w (k+1)).1,next]
  rfl

theorem pulse (w k : Nat) (i : Fin 6) :
    pin w (6*k+i.val+1) 0=call (code i) (tape w (6*k+i.val)%256) := by
  have p := (Loop.schedule code w (6*k+i.val)).2.2
  rw [Clock.position] at p
  exact p

theorem mux (w k : Nat) :
    pin w (6*k+3) 0=choose (pin w (6*k+2) 0) (pin w (6*k+2) 4) (pin w (6*k+2) 6) := by
  rw [show pin w (6*k+3) 0=call six (tape w (6*k+2)%256) from pulse w k 2,
    field,field,field,(before w k).1,select]
  rfl

theorem enabled (w k : Nat) (e : pin w (6*k+3) 2=true) :
    pin w (6*k+4) 0=nand (pin w (6*k+3) 0) (pin w (6*k+3) 5) := by
  rw [show pin w (6*k+4) 0=call six (tape w (6*k+3)%256) from pulse w k 3,
    field,field,(before w k).2.1]
  rw [field,(before w k).2.1] at e
  exact fires _ e

theorem context (w : Nat) : tape w 4=result w := (before w 0).2.2

theorem returnAt (w : Nat) (i : Nat) : pin w 8 i=(again (result w)).testBit i := by
  have h := incoming w 0
  change tape w 8=again (tape w 4) at h
  rw [field,h,context]

theorem grow {w n : Nat} (h : Loop.Width w n) (k : Nat) : Loop.Width (tape w (6*k)) (n+54*k) := by
  rw [show 54*k=9*(6*k) by omega]
  exact Loop.width (Loop.ring code) 0 h _

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Logic.Return
