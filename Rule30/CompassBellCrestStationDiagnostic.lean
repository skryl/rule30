import Rule30.CompassBellCrestStationProof

/-!
Independent one-cell interventions exactly at the generated mark.
All times below count from the modified snapshot. These comparisons
are separate from the unmodified trajectories in StationProof.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Station
open Queue.Tower (waiting)
open Queue.Tower.Sentry (outcome finish chain rev walk)
open Watched.Control (Gap First)

def changed (b : Bool) (i : Int) := Queue.Tower.Sentry.flip (run (line b) 396) i

private def test (b : Bool) (i : Nat) (a : Bool) (n : Nat) :=
  Queue.Tower.Sentry.count (fun z => Queue.Tower.Sentry.count (finish a n) 4 396 (z ^^^ 2^i)) 396 0 (image b)

private theorem cycle (n : Nat) :
    Watched.Control.ground (10*n)=Watched.Control.ground 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.mul_succ,Watched.Control.period,ih]

private theorem confirms {b a : Bool} {n i : Nat}
    (f : test b i a n=true) (e : 10*n+13≤3662) :
    outcome (changed b (1+↑i)) a (4+10*n) := by
  unfold test at f
  obtain ⟨z,v,g⟩ := walk f
  obtain ⟨u,p,d⟩ := walk v
  have h := (covered b).advance (n:=3666) (m:=396) (by decide)
  change Gap (waiting (image b)) 396 _ at g
  rw [g.eq] at h
  have l := h.flip (1+↑i)
  rw [rev] at l
  change Same (changed b (1+↑i)) _ 3666 at l
  have r := l.gap d (by decide)
  have q := l.advance (n:=3662) (m:=4) (by decide)
  rw [d.eq,show 396+4=10*40 by decide,cycle] at q
  exact chain r (q.checked e p)

set_option maxRecDepth 8000
set_option maxHeartbeats 8000000

theorem suppressesLower : ¬Watched.alarm.eventually (changed true 444) := by
  apply confirms (b:=true) (a:=false) (n:=243) (i:=443) _ (by decide)
  decide +kernel

theorem suppressesMark : ¬Watched.alarm.eventually (changed true 450) := by
  apply confirms (b:=true) (a:=false) (n:=198) (i:=449) _ (by decide)
  decide +kernel

theorem suppressesHead : ¬Watched.alarm.eventually (changed true 458) := by
  apply confirms (b:=true) (a:=false) (n:=234) (i:=457) _ (by decide)
  decide +kernel

theorem induces : First (changed false 444) 2714 := by
  apply confirms (b:=false) (a:=true) (n:=271) (i:=443) _ (by decide)
  decide +kernel

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Station
