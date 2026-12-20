import Rule30.LampStopBorrowDockPlan
import Rule30.LampStopBorrowDrumBoard

/-!
Direct finite installation. One control cell chooses the initial bit.
All input sites are independent of it, and only the job widths set
the location of the control and the stationary detector's report date.
-/
namespace Rule30.LampStop.Borrow.Landing
open Grid.Revisit.PhaseCounter
open HiddenTile.Register (detector)
open HiddenTile.Relay (put)
open HiddenTile.Restart (Past)
open Diagonal.Packets (readAt)
open Script (Job ticks code value)
open Drum (western west_read)

def deadline (v : List Job) := ticks v+1
def start (v : List Job) := origin (deadline v)
def board (x : Row) (g : Bool) (v : List Job) : Row := fun i =>
  if i<start v then western (start v) (wire (deadline v) (code v)) i else
  if i=start v then false else if i=start v+1 then g else x i

theorem ready (x : Row) (g : Bool) (v : List Job) :
    Plan (board x g v) (start v) g v (deadline v) := by
  constructor
  · funext t
    have e (i : Int) (l : i+t<start v) :
        run (board x g v) t i=run (western (start v) (wire (deadline v) (code v))) t i := by
      apply light_cone
      intro a _ r
      rw [board,if_pos (by omega)]
    rw [←west_read (start v) (wire (deadline v) (code v)),readAt,readAt,e _ (by omega),
      e _ (by omega)]
  simp [board,readAt,run,show ¬start v+1<start v by omega,show start v+1≠start v by omega]

theorem enable (x : Row) (g : Bool) (v : List Job) (b : Bool) :
    put (board x g v) (start v+1) b=board x b v := by
  funext i
  by_cases h : i=start v+1
  · subst i;simp [board,put,show ¬start v+1<start v by omega,show start v+1≠start v by omega]
  simp [board,put,h]

theorem east (x : Row) (g : Bool) (v : List Job) (i : Int) (h : start v+1<i) :
    board x g v i=x i := by
  rw [board,if_neg (by omega),if_neg (by omega),if_neg (by omega)]

theorem arrived (x : Row) (g : Bool) (v : List Job) :
    Boundary (board x g v) (deadline v) (deadline v) (value g v) :=
  (ready x g v).reached (by unfold start origin deadline;omega)

theorem west (x : Row) (g : Bool) (v : List Job) :
    Past (board x g v) (limit (deadline v) (deadline v)) :=
  (arrived x g v).past

theorem alarm (x : Row) (g : Bool) (v : List Job) (s : Nat) :
    detector.fires (run (board x g v) s) ↔ s=Dock.date (deadline v) ∧ value g v=true :=
  (arrived x g v).detect (k:=0) rfl s

theorem ever (x : Row) (g : Bool) (v : List Job) :
    detector.eventually (board x g v) ↔ value g v=true :=
  ⟨fun ⟨s,h⟩ => ((alarm x g v s).mp h).2,
    fun h => ⟨_,(alarm x g v _).mpr ⟨rfl,h⟩⟩⟩

theorem edit (x : Row) (g : Bool) (u v : List Job) (b : Bool) (s : Nat) :
    let y := run (board x g (u++v)) (ticks u)
    let i := start (u++v)-↑(ticks u)
    y (i+1)=value g u ∧
    (detector.fires (run (put y (i+1) b) s) ↔
      s+ticks u=Dock.date (deadline (u++v)) ∧ value b v=true) :=
  (ready x g (u++v)).causal rfl rfl b s

theorem literal (x : Row) (g : Bool) (u v : List Job) (f : Command.Op) (q b : Bool)
    (h : Command.mask f=4) (s : Nat) :
    let w := u++.op f q::v
    let y := run (board x g w) (ticks u)
    let i := start w-↑(ticks u)
    y (i-3)=q ∧
    (detector.fires (run (put y (i-3) b) s) ↔
      s+ticks u=Dock.date (deadline w) ∧ value (Command.gate f (value g u) b) v=true) := by
  have a := (ready x g (u++.op f q::v)).cut
  have e := a.set h b
  refine ⟨(Script.command a.regular).1,e.detect ?_ ?_ s⟩
  · unfold start origin deadline
    rw [Script.ticks_append,Script.ticks,Script.ticks,Job.ticks,Job.ticks]
    omega
  unfold deadline
  rw [Script.ticks_append,Script.ticks,Script.ticks,Job.ticks,Job.ticks]
  omega

end Rule30.LampStop.Borrow.Landing
