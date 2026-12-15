import Rule30.CompassBellCrestClimbSchedule

/-!
Complete construction on every literal binary input. The
register compares one pair per candidate marker position in
the current generation, with one silent pair per pass as a
minimum. The passive reader is independent of this schedule.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Climb
open Pulse (Word)
open Plan (Target)
open Watched (alarm)
open Aligned (Before First frame)

def series : Series target where
  batches w := depth w+1
  line := route
  width := width
  positive s := Nat.add_pos_left (by decide) _
  started w := Nat.zero_lt_succ _
  occupied := occupied
  aligned w d h := (validLine (w:=w) (d:=d) h).1
  current w d h := (validLine (w:=w) (d:=d) h).2
  early _ _ h := bound h

def evaluate (w : Word) := current w
theorem accurate : Series.Correct evaluate := fun _ _ _ => rfl

def construction := series.construction accurate
def code := series.code
def row (w : Word) := code.row w
def reaches (w : Word) := Halts CTS.next target.marked (CTS.initial target.prog w)

theorem exact (w : Word) : alarm.eventually (row w) ↔ reaches w := series.exact accurate w

theorem interval {w : Word} {d : Nat} (h : First target (target.start w) d) :
    ∃ i, series.elapsed w d≤i ∧ i<series.elapsed w (d+1) ∧
      Watched.Control.First (row w) (400*i+301) := series.interval h

theorem certificate : ∃ c : target.Construction (id : Word → Word),
    c.enc=code ∧ c.det=alarm ∧
    c.ticks=(fun s => 400*width s) ∧
      ∀ w,c.det.eventually (c.enc.row w) ↔ reaches w :=
  ⟨construction,rfl,rfl,rfl,exact⟩

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Climb
