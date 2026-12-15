import Rule30.CompassBellCrestLoomHot

/-!
Restoring the control bit reinstates the exact continuation
of the alternate source installation, with the same absolute
alarm times. The statement quantifies over the whole future.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Fold.Loom
open Pulse (Word)
open HiddenTile
open Difference (detector firstAt)

variable {x : Row} {u v : Letters} {w z : Word} {k : Nat}

theorem flatBefore (p : Holds (u++v) x)
    (g : ∀t<41069*u.length,¬detector.fires (run x t)) : Flat u := by
  induction u generalizing x with
  | nil => exact fun _ h => by contradiction
  | cons a u ih =>
    rw [List.cons_append] at p
    rw [List.length_cons] at g
    have q : a.1=a.2 := by
      obtain ⟨b,c⟩ := a
      change b=c
      by_cases l : b=c
      · exact l
      rw [show c=(!b) by cases b <;> cases c <;> first | rfl | contradiction] at p
      exact False.elim (g _ (by unfold delay;split <;> omega) (pulse p).1)
    have z := (handoff p q).1
    have f : Flat u := by
      apply ih z
      intro t l
      rw [←run_add]
      exact g _ (by omega)
    intro a l
    rcases List.mem_cons.mp l with rfl|l
    · exact q
    exact f _ l

def altered (w : Word) (k : Nat) :=
  Restart.reset (run (board w) (41069*k+24004))

theorem route (e : Change (script w) (script z) k idle (true,false))
    (g : ∀t<41069*k,¬detector.fires (run (board w) t)) :
    firstAt (board z) (whenAt k true) ∧
    (∀t,firstAt (board w) (41069*k+24004+t) ↔ firstAt (altered z k) t) := by
  obtain ⟨a,b,c,d,rfl⟩ := e
  have f := installed w
  have q := installed z
  rw [c] at f
  rw [d] at q
  have r := flatBefore f g
  obtain ⟨p,s⟩ := crossed f r
  obtain ⟨i,j⟩ := crossed q r
  obtain ⟨y,l⟩ := handoff p rfl
  obtain ⟨m,n⟩ := cancel i
  refine ⟨(Restart.resumeTime j).mpr ⟨_,rfl,(reportBit i).2⟩,?_⟩
  intro t
  rw [altered,run_add]
  change _ ↔firstAt (cut _) _
  rw [Restart.resumeTime s,Restart.resumeTime n]
  constructor
  · rintro ⟨r,h,o⟩
    obtain ⟨u,a,b⟩ := (Restart.resumeTime l).mp o
    rw [Restart.reading _ y] at b
    exact ⟨_,by omega,(Restart.reading _ m _).mpr b⟩
  rintro ⟨u,h,o⟩
  rw [Restart.reading _ m] at o
  exact ⟨41069+u,by omega,(Restart.resumeTime l).mpr
    ⟨_,rfl,(Restart.reading _ y _).mpr o⟩⟩

theorem positionMono {h j : Nat} (e : j<h) (n m : Nat) :
    position h n m 0 j<position h n m 1 j := by
  induction h generalizing j m with
  | zero => omega
  | succ h ih =>
    cases j
    · rw [position,position,stride,Nat.mul_zero,Nat.mul_one];omega
    case succ j =>
      have z := ih (j:=j) (by omega) (2*m)
      rw [position,position];omega

def double (h j : Nat) (d : Bool) := seed h [spike true j,spike d j]
def atFirst (h j : Nat) := slot h 2 0 j
def atSecond (h j : Nat) := slot h 2 1 j

theorem doubleRoute {h j : Nat} (l : j<h) (d : Bool) :
    First (double h j d) (8*atFirst h j+5) ∧
    firstAt (board (double h j d)) (whenAt (atFirst h j) true) ∧
    firstAt (altered (double h j d) (atFirst h j))
      (whenAt (atSecond h j) d-(41069*atFirst h j+24004)) := by
  have z := (single true j).script l [] [spike d j]
  rw [different,show probe (0,0) j=idle by simp [probe,idle]] at z
  have u : firstAt (board (seed h [(0,0),spike d j])) (whenAt (atSecond h j) d) :=
    (live (u:=[(0,0)]) (v:=[]) (by simp [Equal]) (by simp [Equal]) l d).2
  have q : atFirst h j<atSecond h j :=
    Nat.add_lt_add_left (positionMono l 2 1) h
  have f : 41069*atFirst h j+24004≤whenAt (atSecond h j) d := by unfold whenAt;omega
  obtain ⟨a,b⟩ := route z (fun t lt hit =>
    Nat.not_le_of_lt (show t<whenAt (atSecond h j) d from
      Nat.lt_of_lt_of_le lt (Nat.le_trans (Nat.le_add_right _ _) f)) (u.2 _ hit))
  refine ⟨(valid _ _).first a,a,?_⟩
  apply (b _).mp
  change firstAt _ (41069*atFirst h j+24004+_)
  rw [Nat.add_sub_of_le f];exact u

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Fold.Loom
