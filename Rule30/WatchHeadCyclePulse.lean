import Rule30.WatchHeadCycleRow

/-!
The short pulse at sites 25 through 28 occurs even on the four
negative inputs. The fixed output at sites 0 and 1 is selective.
The times below are used only to certify ordinary Rule 30 traces.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Cycle
open FirstMark (Input tape covers)
open Watched.Control (Gap allows after act)

/-- First receiver activation, in units of 20 ordinary ticks. -/
def turns : Input → Nat
  | .blank => 137
  | .z => 93
  | .i => 87
  | .zz => 152
  | .zi => 358
  | .iz => 152
  | .ii => 312

/-- First 01, or a time certifying permanent silence. -/
def stamp : Input → Nat
  | .blank => 3140
  | .z => 2220
  | .i => 2140
  | .zz => 4780
  | .zi => 12186
  | .iz => 3330
  | .ii => 16670

def roundsAfter (k : Input) := (stamp k-20*(turns k+1))/10

/-- Either of the two low ticks in each ten-tick wall period may report. -/
def offset : Input → Nat
  | .zi => 6
  | _ => 0

private def test (k : Input) (y : Nat) :=
  let n := roundsAfter k
  if offset k=0 then finish (yes k) n y else
    allows n y && !(after y n).testBit 0 && (act 5 (after y n)).testBit 0

private theorem close {k : Input} {y : Nat} (h : test k y=true) :
    outcome (waiting y) (yes k) (10*roundsAfter k+offset k) := by
  unfold test at h
  dsimp only at h
  split at h
  · rename_i e
    rw [e,Nat.add_zero]
    exact sealed h
  rename_i e
  have r : yes k=true ∧ offset k=6 := by cases k <;> first | contradiction | decide
  rw [r.1,r.2]
  simp only [Bool.and_eq_true,Bool.not_eq_true'] at h
  exact Watched.Control.reports_later _ _ h.1.1 h.1.2 h.2

private def endTrace (k : Input) (y : Nat) :=
  active y && count (test k) 7 13 (word y 13)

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
  obtain ⟨_,l,f⟩ := last (m:=7) (t:=13) (by decide) v.2
  rw [show stamp k=20*turns k+13+7+(10*roundsAfter k+offset k) by cases k <;> decide]
  exact chain ((g.trans u).trans f) (close l)

theorem unqualified (k : Input) :
    First false (encode.row (tape k)) (20*turns k+19) := by
  rw [prepared]
  exact (pulse k).1.flag.2 rfl

theorem exactAlarm (w : Pulse.Word) (h : w.length≤2) :
    Watched.alarm.eventually (encode.row w) ↔ marked w := by
  obtain ⟨k,rfl⟩ := covers w h
  rw [prepared,classification]
  exact verdict (pulse k).2

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Cycle
