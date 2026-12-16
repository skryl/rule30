import Rule30.MovingReelHingeWord

/-!
All claims here refer to a single initial row for the two commands.
The final diagnostic deliberately changes one cell on a separate run.
-/
namespace Rule30.MovingReel.Hinge
open Ballot (Code seed Marked Pins)
open Rotor.Front.Pair.Compass.Queue.Flare (lit first)
open Rotor.Front.Pair.Compass.Growth.Counter.Stop (detector)
open Needle (word alphabet)
open Spark (altered)

variable {m i : Nat} {p : Fin m → Two.Instr (Fin m)}
variable {n z r h : Fin m} (s : Two.Config (Fin m)) (e : Pair p s.pc n z r h)

theorem seam (r : Fin m) :
    Clasp.scan (row r (word s)) (2^s.x)=left (extra s.x) := by
  rw [launch,build,both,List.append_assoc,←count s.x]
  cases g : extra s.x with
  | zero =>
    change [Clasp.port (seed (none::_))]=[none]
    rw [seed,Clasp.pins (Ballot.read ..)]
  | succ k =>
    have l : (left (k+1)).length=k+1+1 := by simp [left,high]
    have a : Clasp.First (left (k+1)) 0 true := ⟨_,rfl⟩
    have d := Clasp.liveChart (left (k+1)) (right (extra s.y)++body r (word s)) a
    rwa [l] at d

include e

theorem reusable :
    let a := run (row r (word s)) (143*(2^s.x-1))
    let b := run (row r (word s)) (143*2^s.x)
    Pins a none ∧ a 9=b 9 ∧ (if b 9 then n else z)=(Two.step p s).pc ∧
      p (Two.step p s).pc=.decY r (if b 9 then r else h) := by
  rw [launch]
  have g := hand s e (body r (word s))
  have d := (handoff (extra s.x) (extra s.y) (body r (word s))).2.1
  dsimp only [input] at g
  rw [count] at g
  exact ⟨d,g⟩

theorem reports :
    detector.eventually (row r (word s)) ↔ Two.stopped p (Two.step p (Two.step p s)) := by
  rw [launch,alarm s e]

theorem live (a : ¬Two.stopped p (Two.step p (Two.step p s)))
    (l : 3*(word s).length+5≤i) :
    (∀t,¬lit (run (row r (word s)) t)) ∧
    Clasp.output (alphabet m) (atData r (word s)) i=
      (word (Two.step p (Two.step p s))).map some++[none] := by
  have g : ¬(s.x=0 ∧ s.y=0) := fun b=>a ((stopped s e).mpr b)
  constructor
  · rw [launch]
    apply (signal _ _ _).2
    simpa only [absent] using g
  have d := transmit r s g
  have w := cost s r
  rw [Clasp.decode _ d (Nat.le_trans (Nat.le_of_eq w) l),filter r s g,
    second s e,if_neg g]

theorem exit (d : s.y=0) :
    let b := run (row r (word s)) (143*2^s.x)
    Pins b (some false) ∧ Gauge.heard b 163
      (Two.stopped p (Two.step p (Two.step p s))) := by
  rw [launch,stopped s e]
  have g := low (extra s.x) (body r (word s))
  dsimp only [input] at g
  rw [count,absent] at g
  rw [(absent _).mpr d,and_iff_left d]
  exact ⟨g.2.1,g.2.2.2⟩

theorem intervention (a : Two.stopped p (Two.step p (Two.step p s))) :
    let w := row r (word s)
    let v := run w 275
    Rotor.Front.Pair.Compass.Queue.Flare.first w 306 ∧ v 9=false ∧
      Rotor.Front.Pair.Compass.Queue.Flare.first v 31 ∧
      Marked (run (altered v) 11) (seed (body r (word s))) ∧
      ∀t,¬lit (run (altered v) t) := by
  obtain ⟨l,d⟩ := (stopped s e).mp a
  rw [launch,(absent _).mpr l,(absent _).mpr d]
  exact Ballot.veto 1 (body r (word s))

end Rule30.MovingReel.Hinge
