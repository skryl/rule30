import Rule30.PentaTollSwiftRepeatTrailClock
import Rule30.PentaTollSwiftRepeatPathBoot

/-! The same clock is present after either possible entry header,
on each half of a slot. This property survives the shorter restart
and requires no information about the eastern return values. -/
namespace Rule30.Penta.Toll.Swift.Trail
open Rule30.Two.Feedback.Five (Held)
open Rule30.HiddenTile.Holly.Home (period)
open Chart (Pair Label)
open Hold
set_option Elab.async false
set_option maxRecDepth 6000
set_option maxHeartbeats 4000000

variable {x y : Row} {a : Pair} {d : Label}

def Clocks (x : Row) :=
  ∀k : Nat, pad (Recurrent.frame (run x (period*k)) 19)

theorem entryKey {q : Key} (h : Held x ((q.slot d).load y) (q.addr a)) :
    pad (Recurrent.frame x 19) := by
  have s := (q.header (p:=a) (y:=q.endTape d y) h).2.2
  have b := Splice.Signal.mapRun (f:=q.table d) (y:=Gate.tail (skew (skew (skew y)))) s
  rw [←Recurrent.frame_add,padding] at b
  exact ⟨_,b.base⟩

theorem entryBuffer {q : Buffer} (h : Held x ((q.slot d).load y) (q.addr a)) :
    pad (Recurrent.frame x 19) := by
  have s := (q.header (p:=a) (y:=q.endTape d y) h).2.2
  have b := Splice.Signal.mapRun (f:=q.table d) (y:=Gate.tail (skew (skew (skew y)))) s
  rw [←Recurrent.frame_add,padding] at b
  exact ⟨_,b.base⟩

theorem startPad (f : Bool) (m : Kind)
    (h : Held x ((Hold.first f m).load y) (Hold.entry f m a)) : pad (Recurrent.frame x 19) := by
  cases f with
  | true => exact entryKey (q:=m.first) (d:=m.second.addr) (y:=y) (a:=a) h
  | false =>
    cases m with
    | skip => exact entryBuffer (q:=.dark) (d:=Key.idle.addr) (y:=y) (a:=a) h
    | oneLow => exact entryBuffer (q:=.dark) (d:=Key.low.addr) (y:=y) (a:=a) h
    | oneHigh => exact entryBuffer (q:=.branch) (d:=Key.idle.addr) (y:=y) (a:=a) h
    | choose => exact entryBuffer (q:=.branch) (d:=Key.low.addr) (y:=y) (a:=a) h
    | triple => exact entryKey (q:=.last) (d:=Key.last.addr) (y:=y) (a:=a) h
    | stop => exact entryBuffer (q:=.dark) (d:=Key.burst.addr) (y:=y) (a:=a) h

theorem slots {p : Hold.Program} {s : Boot.Menu} (h : Boot.Fits x p s) : Clocks x := by
  intro k
  obtain ⟨j,rfl|rfl⟩ := halves k
  · rw [show period*(2*j)=length*j by unfold period length;omega]
    exact startPad (Boot.openGroup s j) (p j).mode (a:=Boot.pair x p s j)
      (y:=gate (Toll.flight (Boot.mid p s j (Boot.supply p s (j+1))))) (h.live j).installed
  let y := Boot.supply p s (j+1)
  let a := Boot.pair x p s j
  have w : Carries (Boot.lead p s j) (Boot.face p s j a) ((p j).mode.second.addr a) :=
    carries _ _ _
  have b : Held (run (run x (length*j)) period) (Boot.mid p s j y) ((p j).mode.second.addr a) :=
    w.round (h.live j).installed
  rw [show period*(2*j+1)=length*j+period by unfold period length;omega,run_add]
  exact entryKey (q:=(p j).mode.second) (d:=Boot.dest p s j) (a:=a)
    (y:=gate (if Boot.take s j then Eye.flight y else Toll.flight y)) b

open Boot.Short in
theorem real (w : List Literal.Token) : Clocks (armed w) := by
  intro k
  rw [restart,←run_add,show length*n w+period*k=period*(2*n w+k) by
    unfold length period;omega]
  exact slots (loaded w) _

end Rule30.Penta.Toll.Swift.Trail
