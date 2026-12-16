import Rule30.MovingReelClaspPin

/-!
The local report tests entry to a halt, including the case where
the input is already stopped. On every other instruction a physical
marker protects the archived input and the complete output stream.
-/
namespace Rule30.MovingReel.Clasp
open Ballot (seed Code Pins Marked)
open Spool (Frames archive finish bits)
open Needle (Glyph word alphabet route budget)
open Rotor.Front.Pair.Compass.Queue.Flare (lit bit)
open Rotor.Front.Pair.Compass.Growth.Counter.Stop (detector)

def header : Code := [some false,some true,none]

variable {m i n : Nat} (p : Fin m → Two.Instr (Fin m))

def frames (w : List (Glyph (Fin m))) := finish (archive w++route p w)
def message (w : List (Glyph (Fin m))) :=
  (bits (Spool.alphabet (alphabet m)) (frames p w)).map some
def tape (w : List (Glyph (Fin m))) := gate p w++(header++message p w)
def row (w : List (Glyph (Fin m))) := seed (tape p w)

theorem exterior (w : List (Glyph (Fin m))) (j : Int)
    (l : j<Ballot.start (tape p w) ∨ -40<j) :
    row p w j=bit (246+j) := Ballot.exterior _ _ l

variable (s : Two.Config (Fin m))

def atData (w : List (Glyph (Fin m))) := run (row p w) (143*(w.length+2))

theorem choice :
    let y := row p (word s)
    let k := slot p s
    (run y (143*k)) 9=false ∧ Pins (run y (143*k)) (some (offer (p (Two.step p s).pc))) ∧
      Gauge.heard y (143*k+163) (Two.stopped p (Two.step p s)) := by
  have a := (priority p s).report (header++message p (word s))
  have h : offer (p (Two.step p s).pc)=false ↔ Two.stopped p (Two.step p s) := by
    unfold Two.stopped
    cases p (Two.step p s).pc <;> simp [offer]
  exact ⟨a.1,a.2.1,by rw [←h];exact a.2.2⟩

theorem alarm :
    detector.eventually (row p (word s)) ↔ Two.stopped p (Two.step p s) :=
  (choice p s).2.2.correct

theorem protectedRun (a : ¬Two.stopped p (Two.step p s)) :
    Marked (run (row p (word s)) (143*(gate p (word s)).length))
      (seed (header++message p (word s))) := by
  have e : offer (p (Two.step p s).pc)=true := by
    unfold Two.stopped at a
    cases h : p (Two.step p s).pc <;> first | rfl | contradiction
  have f := priority p s
  rw [e] at f
  exact f.pass _

theorem released (a : ¬Two.stopped p (Two.step p s)) :
    holds (Spool.alphabet (alphabet m)) (atData p (word s)) (frames p (word s)) := by
  have h := protectedRun p s a
  rw [atData,show 143*((word s).length+2)=
    143*(gate p (word s)).length+143*header.length by
    have := duration p s;change _=_+143*3;omega,run_add]
  exact h.visit

theorem successor (a : ¬Two.stopped p (Two.step p s)) (l : budget (word s).length≤n) :
    output (alphabet m) (atData p (word s)) n=(word (Two.step p s)).map some++[none] := by
  have h : ¬Two.stopped p s := by
    intro g
    have d : Two.step p s=s := by rw [Two.step,show p s.pc=.halt from g]
    rw [d] at a;exact a g
  rw [decode _ (released p s a) (Nat.le_trans (Needle.space p _) l),Needle.live p s h]

theorem quiet (a : ¬Two.stopped p (Two.step p s)) (t : Nat) :
    ¬lit (run (row p (word s)) t) := (choice p s).2.2.2 a t

end Rule30.MovingReel.Clasp
