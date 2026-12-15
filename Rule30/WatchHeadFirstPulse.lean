import Rule30.WatchHeadFirstRow

/-!
The short pulse at sites 25 through 28 occurs even on the three
negative inputs. The fixed output at sites 0 and 1 is selective.
The times below are used only to certify ordinary Rule 30 traces.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.FirstMark
open Watched.Control (Gap)

/-- First receiver activation, in units of 20 ordinary ticks. -/
def turns : Input → Nat
  | .blank => 118
  | .z => 10
  | .i => 15
  | .zz => 5
  | .zi => 68
  | .iz => 726
  | .ii => 119

/-- First 01, or a time certifying permanent silence. -/
def stamp : Input → Nat
  | .blank => 6060
  | .z => 3980
  | .i => 15390
  | .zz => 1120
  | .zi => 1630
  | .iz => 18260
  | .ii => 4370

def roundsAfter (k : Input) := (stamp k-20*(turns k+1))/10

private def endTrace (k : Input) (y : Nat) :=
  active y && answer (yes k) (roundsAfter k) (word y 13)

set_option maxRecDepth 7000
set_option maxHeartbeats 8000000
set_option Elab.async false

private theorem trace (k : Input) :
    inspect (turns k) (endTrace k) (load (tape k))=true := by
  cases k <;> decide +kernel


theorem pulse (k : Input) :
    signalAt (start (tape k)) (turns k) true ∧
    outcome (start (tape k)) (yes k) (stamp k) := by
  have p := trace k
  rw [inspect_eq] at p
  obtain ⟨z,h,v,r,d⟩ := through (charged _) p false
  rw [endTrace,Bool.and_eq_true] at v
  refine ⟨⟨z,h,v.1,r,d⟩,?_⟩
  have g : Gap (start (tape k)) (20*turns k) (installed z) := ⟨r,d.1⟩
  have u : Gap (installed z) 13 (Watched.Control.build (Watched.Control.ground 13) (word z 13)) :=
    ⟨(stage h 13 (by decide)).2,fun t l => baseline h t (by omega)⟩
  rw [show stamp k=20*turns k+13+(7+10*roundsAfter k) by cases k <;> decide]
  exact chain (g.trans u) (tail v.2)

theorem unqualified (k : Input) :
    First false (encode.row (tape k)) (20*turns k+19) := by
  rw [prepared]
  exact (pulse k).1.flag.2 rfl

theorem exactAlarm (w : Pulse.Word) (h : w.length≤2) :
    Watched.alarm.eventually (encode.row w) ↔ marked w := by
  obtain ⟨k,rfl⟩ := covers w h
  rw [prepared,classification]
  exact verdict (pulse k).2

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.FirstMark
