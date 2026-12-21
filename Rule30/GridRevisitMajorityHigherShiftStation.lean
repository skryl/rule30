import Rule30.GridRevisitMajorityHigherShiftOrbit
import Rule30.GridRevisitMajorityHigherTripleProgram
import Rule30.HiddenTileFirCore

/-!
Two stationary sites on the very same loaded row. The first receiver
recognizes the program output with an all-time word. At a second site
the valuation-dependent failure switches a one- or two-tick read.
This second read is an ordinary gate with an external observation
schedule. The two stationary sites are independent of the input.
-/
namespace Rule30.Grid.Revisit.Majority.Higher.Shift.Orbit
open RingScan (Tape)
open Selector.Weighted (total)
open Lever (power)
open Sweep (index)
open LampStop.Borrow.Script (Job)
open HiddenTile.Register (detector)
open HiddenTile.Fir (view view_run)
open Triple (repair extra result)
open Wire.Head (lag operand)
set_option maxHeartbeats 1000000
set_option Elab.async false

def station (w : List Nat) (v : List Job) := Receiver.offset w (radius w) v
def centered (w : List Nat) (a : Tape) (v : List Job) :=
  view (Receiver.board w (radius w) v a) (station w v)
def scheduled (w : List Nat) (k : Nat) := Lever.port 1 w+15+index k
def fired (w : List Nat) (a : Tape) (k : Nat) := arrival w a+(index k/2+2)
def location (w : List Nat) (a : Tape) (k : Nat) := Triple.site (entry w a 0) (index k)
def normal (k : Nat) := Triple.signal (Triple.odd (index k)) (Triple.odd (index k/2)) false

variable {w : List Nat} {a : Tape} {k m : Nat}

theorem shift (w : List Nat) (a : Tape) (v : List Job) :
    centered w a v=Layout.board w (stage (radius w) (Receiver.stream w (radius w) v)) a 0 := by
  funext i
  rw [centered,HiddenTile.Fir.view,Receiver.board,Layout.board,Layout.board,station]
  congr 1
  omega

theorem latency (w : List Nat) (a : Tape) (k : Nat) :
    fired w a k≤scheduled w k ∧ scheduled w k=2238+534*w.length+1216*w.sum+index k := by
  have z := Layout.size w
  have g := Selector.Weighted.Timer.limited w a
  unfold fired arrival scheduled
  unfold Layout.contact Shift.time at *
  omega

theorem arrived (h : total w a=power k (2*m+1)) (v : List Job) :
    Triple.Arrival (centered w a v) (fired w a k) (location w a k) (normal k) (scheduled w k) := by
  rw [shift]
  exact (track h (Receiver.stream w (radius w) v) 0).atStation
    (fun _=>guard _ _ _ _ _) (by unfold entry Layout.axis scheduled arrival;omega) (latency w a k).1

theorem higher (h : total w a=power k (2*m+1)) (v : List Job) :
    let x := centered w a v
    let u := scheduled w k
    run x (arrival w a) (↑(arrival w a)-↑u-3)=data w a (index k+3) := by
  dsimp only
  have z := (Sweep.finish (ready w a (radius w) (Receiver.stream w (radius w) v) 0)).data _ (room h)
  rw [behind] at z
  rw [shift,show ↑(arrival w a)-↑(scheduled w k)-3=entry w a 0-1-↑(index k+3:Nat) by
    unfold scheduled entry Layout.axis arrival;omega]
  exact z

theorem both (h : total w a=power k (2*m+1)) (v : List Job) (s : Nat) :
    let board := Receiver.board w (radius w) v a
    let x := centered w a v
    let u := scheduled w k
    let t := fired w a k
    let p := location w a k
    let z := extra x (arrival w a) u t
    let q := run x (u+1)
    let r := run (repair x t p (normal k)) (u-t+1)
    let f := run z (u-t+1)
    let y := run (Triple.put z p (normal k)) (u-t+1)
    (detector.fires (run board s) ↔
      s=Receiver.date w (radius w) v ∧ Receiver.result w (radius w) v a=true) ∧
    q 0=run board (u+1) (station w v) ∧
    run board (u+1+lag q 0) (station w v)=(q 0 ^^ operand q 0) ∧
    lag q 0+lag r 0=3 ∧
    (operand q 0 ^^ operand f 0 ^^ operand r 0 ^^ operand y 0)=true ∧
    (result q 0 ^^ result f 0 ^^ result r 0 ^^ result y 0)=true := by
  refine ⟨Receiver.alarm _ _ _ _ (positive _) s,?_,?_,
    (arrived h v).dispatch (s:=arrival w a) (by unfold fired;omega) 0⟩
  · rw [centered,view_run,HiddenTile.Fir.view,Int.add_zero]
  have g := Wire.Head.execute (centered w a v) 0 (scheduled w k+1)
  rw [centered] at g ⊢
  conv at g => lhs;rw [view_run,HiddenTile.Fir.view,Int.add_zero]
  exact g

end Rule30.Grid.Revisit.Majority.Higher.Shift.Orbit
