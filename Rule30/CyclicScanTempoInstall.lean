import Rule30.CyclicScanTempoBoard

/-! An arbitrary raw scan drives the fresh Duet, Bus and Relay inputs.
The final value selects the first empty date on one fixed geometry.
A separate veto gives a permanently active control. -/
namespace Rule30.CyclicScan.Tempo
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
set_option Elab.async false

def count (r m : Nat) (p : Board) := links r (panel (Gate.stage m) p)
def point (r m : Nat) (p : Board) := origin (count r m p) p
def extent (r m : Nat) (p : Board) := point r m p+launch m+87
def seed (r : Nat) (p : Board) (v : Bool) (w : Input) :=
  CyclicScan.Canal.load w (point r w.length p) (tape (count r w.length p) p v)
def date (r m : Nat) (p : Board) (a : Bool) :=
  panel (Gate.stage m) p+reach (count r m p) a+20

variable (r : Nat) (p : Board) (v : Bool) (w : Input)

theorem live :
    let n := count r w.length p
    Entry (run (seed r p v w) (Gate.stage w.length)) (origin n p)
      (tape n p v) (Gate.survives w) :=
  CyclicScan.Canal.handoff _ _ _

theorem signal :
    Route (run (seed r p v w)) (panel (Gate.stage w.length) p)
      (count r w.length p) v (quick p (Gate.survives w)) :=
  route (space _ _) (live r p v w).function

theorem pins :
    let s := Gate.stage w.length
    let d := station (count r w.length p)
    let y := run (seed r p v w)
    y (p.done s) (d+32)=(!(quick p (Gate.survives w))) ∧
    y (panel s p) (d+6)=v ∧ y (panel s p) (d+24)=quick p (Gate.survives w) :=
  ⟨(live r p v w).decideAt.2.2,(signal r p v w).face.pins⟩

theorem first (i : Nat) :
    Meter.Thirteen.FirstAt (Meter.Thirteen.alarm (run (seed r p v w))) i ↔
      v=false ∧ i=date r w.length p (quick p (Gate.survives w)) :=
  (signal r p v w).verdict.2.1 i

theorem gap (r m : Nat) (p : Board) :
    date r m p false=date r m p true+13 := by
  unfold date reach delay;simp;omega

theorem dark (r : Nat) (p : Board) (w : Input) : Quiet (run (seed r p true w)) :=
  (signal r p true w).quiet

theorem start : Lower (seed r p v w) 0 11 := by
  have u := (signal r p v w).prior 0 (by unfold panel;omega)
  exact u.west

theorem repeated (k : Nat) (z : List Bool) :
    let q := Echo.install (k*(encode z).length) (encode z)
    Echo.Sequence z (run (seed r p v q)) (point r q.length p-149) k := by
  let q := Echo.install (k*(encode z).length) (encode z)
  have h : Echo.Protected (run (seed r p v q)) (point r q.length p-149) q := by
    intro t j l
    have e := CyclicScan.Canal.above q (point r q.length p) (tape (count r q.length p) p v)
      t (j+(point r q.length p-149)+2) (by omega)
    rw [show j+(point r q.length p-149)+2+147-point r q.length p=j by omega] at e
    exact e
  exact h.ready.sequence

end Rule30.CyclicScan.Tempo
