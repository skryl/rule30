import Rule30.LampStopBorrowToggleContactForkRay
import Rule30.LampStopBorrowToggleWriteCompare

/-!
Feed the actual arrival into a second computation as its
incoming carry or borrow. Subtracting equal operands keeps
the generated sign live through any number of further stages.
One sign-cell intervention anywhere in flight reverses that
comparison, with all dates and instructions held fixed.
-/
namespace Rule30.LampStop.Borrow.Toggle.Contact.Fork
open HiddenTile (Strip)
open HiddenTile.Restart (ladder under realized Past)
set_option Elab.async false
set_option maxHeartbeats 8600000
set_option maxRecDepth 12000

open Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn.Quart

def jobs (sub : Bool) (w a b : Nat) := program (Write.Arithmetic.check sub w a b)
def compare (x : Row) (k : Nat) (sub : Bool) (w a b : Nat) := mount x (jobs sub w a b) k
def alarmDate (k w : Nat) := Duet.Fork.date k+97+288*w+96

variable {x : Row} {k t r w a b : Nat} {sub v : Bool}

theorem reading (h : Landed x (jobs sub w a b) v r)
    (p : a<2^w) (q : b<2^w) (s : Nat) :
    Probe.detector.fires (run x s) ↔ s=r+97+288*w+96 ∧ Write.Arithmetic.flag sub w a b v := by
  by_cases m : s<r+97
  · exact iff_of_false (h.waiting _ m) (fun z=>by omega)
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt m)
  have g : Fits (run x (r+97)) (Write.Finite.install (Write.Arithmetic.check sub w a b) v) :=
    h.ready
  rw [run_add,Write.Arithmetic.exact_time g p q,
    show (r+97+d=r+97+288*w+96) ↔ d=288*w+96 by omega]

theorem calculation (e : Center.Edge x (rim k))
    (h : Duet.Fork.Front (run x 8) (rim k-8) v) (sub : Bool)
    (p : a<2^w) (q : b<2^w) (s : Nat) :
    Probe.detector.fires (run (compare x k sub w a b) s) ↔
      s=alarmDate k w ∧ Write.Arithmetic.flag sub w a b (Duet.Fork.rotate v k) :=
  reading (land e h (jobs sub w a b)) p q s

theorem counterfactual (e : Center.Edge x (rim k))
    (h : Duet.Fork.Front (run x 8) (rim k-8) v) (sub : Bool)
    (p : a<2^w) (q : b<2^w) (u : 8≤t) (l : t≤Duet.Fork.date k) (s : Nat) :
    Probe.detector.fires (run (altered (compare x k sub w a b) (Duet.Fork.date k) t) s) ↔
      s+t=alarmDate k w ∧ Write.Arithmetic.flag sub w a b (!(Duet.Fork.rotate v k)) := by
  rw [compare,reading (flipped e h (jobs sub w a b) u l) p q s,alarmDate]
  apply and_congr_left
  intro _
  omega

theorem anyWidth (e : Center.Edge x (rim k))
    (h : Duet.Fork.Front (run x 8) (rim k-8) v)
    (p : a<2^w) (u : 8≤t) (l : t≤Duet.Fork.date k) :
    let z := compare x k true w a a
    let z' := altered z (Duet.Fork.date k) t
    (∀s,Probe.detector.fires (run z s) ↔ s=alarmDate k w ∧ Duet.Fork.rotate v k=true) ∧
    (∀s,Probe.detector.fires (run z' s) ↔ s+t=alarmDate k w ∧ Duet.Fork.rotate v k=false) := by
  have g (d : Bool) : Write.Arithmetic.flag true w a a d ↔ d=true := by
    cases d <;> simp [Write.Arithmetic.flag]
  dsimp only
  constructor
  · intro s
    rw [calculation e h true p p,g]
  intro s
  rw [counterfactual e h true p p u l,g]
  cases Duet.Fork.rotate v k <;> simp

end Rule30.LampStop.Borrow.Toggle.Contact.Fork
