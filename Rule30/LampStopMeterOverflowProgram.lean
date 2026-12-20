import Rule30.LampStopMeterOverflowWire
import Rule30.LampStopQuintWireAlarm

/-!
The generated output can run a finite program with the all-time
stationary detector on its final value. The conversion and every
job lie inside the checked prehistory. Changing the source high
result or a later generated instruction changes the remaining
calculation with all other jobs still in place.
-/
namespace Rule30.Grid.Revisit.Visit.Three.Overflow.Coupling.Program
open PhaseCounter
open LampStop.Quint
open Wire (Job)
open Wire.Alarm (origin cutoff)
open HiddenTile.Register (detector)
open HiddenTile.Restart (Past)
set_option maxHeartbeats 14000000
set_option maxRecDepth 10000
set_option Elab.async false

def date (c : Choice) (n : Nat) := boot c+Wire.Alarm.time n
def index (c : Choice) (n : Nat) := origin (date c n) n
def tape (c : Choice) (v : List Job) :=
  Wire.deck (Receiver.endcap (date c v.length) false) (index c v.length) v
def row (c : Choice) (v : List Job) (k : Nat) :=
  launch c (index c v.length) (tape c v) k
def trial (c : Choice) (v : List Job) (k : Nat) :=
  edited (row c v k) (index c v.length+36) true

variable {c : Choice} {x : Row} {k m d : Nat} {v : List Job} {b : Bool}

theorem installed (c : Choice) (v : List Job) (k : Nat) :
    Fits (run (row c v k) (boot c)) (index c v.length)
      (Wire.Alarm.load (date c v.length) v (send c k)) :=
  start c (index c v.length) (tape c v) k

private theorem signal (h : Fits (run x m) (origin d v.length) (Wire.Alarm.load d v b))
    (l : k+m+Wire.Alarm.time v.length=d) (t : Nat) :
    detector.fires (run x t) ↔ t+k=Dock.date d ∧ Wire.eval v b=true := by
  rw [Wire.Alarm.load] at h
  have r := Wire.final h
  rw [show origin d v.length-208*↑v.length=Dock.port d+8 by unfold origin;omega] at r
  have z := Receiver.release r
  have e : d-k=m+(522*v.length+7) := by unfold Wire.Alarm.time at l;omega
  rw [←run_add,←run_add,←e] at z
  rw [Sentry.reached (k:=k) (d:=d) (by omega) z.1,z.2]
  cases Wire.eval v b <;> simp [branch] <;> decide

theorem alarm (c : Choice) (v : List Job) (k t : Nat) :
    detector.fires (run (row c v k) t) ↔ t=Dock.date (date c v.length) ∧ Wire.eval v (send c k)=true :=
  signal (k:=0) (m:=boot c) (b:=send c k) (v:=v) (d:=date c v.length)
    (installed c v k) (by unfold date;omega) t

theorem ever (c : Choice) (v : List Job) (k : Nat) :
    detector.eventually (row c v k) ↔ Wire.eval v (send c k)=true :=
  ⟨fun ⟨t,a⟩ => ((alarm c v k t).mp a).2,fun a => ⟨_,(alarm c v k _).mpr ⟨rfl,a⟩⟩⟩

theorem highFlip (c : Choice) (v : List Job) (k t : Nat) :
    detector.fires (run (trial c v k) t) ↔
      t+5=Dock.date (date c v.length) ∧ Wire.eval v (!(send c k))=true := by
  have r := receive c (index c v.length) (tape c v) k true
  rw [Bool.xor_true] at r
  exact signal (x:=trial c v k) (k:=5) (m:=boot c-5) (b:=!(send c k)) (v:=v)
    (d:=date c v.length) r (by unfold date boot;omega) t

def steering (c : Choice) (n : Nat) := boot c+(522*n+42)
def change (c : Choice) (v : List Job) (k n : Nat) (e : Bool) :=
  Wire.forced (run (row c v k) (boot c)) (index c v.length) n e

theorem instruction (c : Choice) (u v : List Job) (a : Job) (k : Nat) :
    let x := row c (u++a::v) k
    let j := index c (u++a::v).length-208*↑u.length
    run x (boot c+522*u.length) (j-4)=Wire.eval u (send c k) ∧
    run x (steering c u.length) (j-30)=(Wire.eval u (send c k) ^^ a.operand) := by
  dsimp only [steering]
  rw [run_add,run_add (row c (u++a::v) k)]
  exact Wire.command (z:=Receiver.endcap (date c (u++a::v).length) false)
    (installed c (u++a::v) k)

theorem altered (c : Choice) (u v : List Job) (a : Job) (k : Nat) (e : Bool) (t : Nat) :
    detector.fires (run (change c (u++a::v) k u.length e) t) ↔
      t+steering c u.length=Dock.date (date c (u++a::v).length) ∧
      Wire.eval v (Wire.response a.table (Wire.eval u (send c k)) e)=true := by
  let d := date c (u++a::v).length
  have g := installed c (u++a::v) k
  rw [Wire.Alarm.load] at g
  have z := Wire.redirect g e
  rw [show index c (u++a::v).length-208*↑u.length-208=origin d v.length by
    unfold index origin d;rw [List.length_append,List.length_cons];omega] at z
  exact signal (x:=change c (u++a::v) k u.length e) (k:=steering c u.length)
    (m:=480) (d:=d) (v:=v) (b:=Wire.response a.table (Wire.eval u (send c k)) e) z
    (by unfold steering d date Wire.Alarm.time;rw [List.length_append,List.length_cons];omega) t

theorem exterior (c : Choice) (v : List Job) (k : Nat) :
    Past (row c v k) (cutoff (date c v.length) v.length-360-4*↑c.ticks) ∧
    (∀i,index c v.length+74<i → row c v k (i+20)=row c v k i) ∧
    ∀r i,i≠index c v.length+37 → i≠index c v.length+39 → i≠index c v.length+41 →
      row c v k i=row c v r i := by
  have r := Receiver.bounded (date c v.length)
  have p := Wire.west (Receiver.finite (date c v.length) false) (index c v.length) v
    (by unfold index origin;omega)
  exact ⟨west p (by unfold index origin;omega) _ _,east _ _ _ _,independent _ _ _ _⟩

end Rule30.Grid.Revisit.Visit.Three.Overflow.Coupling.Program
