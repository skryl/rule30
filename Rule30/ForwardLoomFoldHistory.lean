import Rule30.ForwardLoomFoldResult

/-! On arbitrary tapes, all real launches up to the common
horizon have a calibrated empty cell. For a successful input the
very first empty cell is the one controlling the oscillator. -/
namespace Rule30.ForwardLoom.Fold
open Rotor.Front.Pair.Compass.Queue.Flare.Focus
open Rotor.Front.Pair.Compass.Queue.Flare.Focus.Path (state live reaches move)
open Rotor.Front.Pair.Compass.Queue.Fast renaming shape → rawShape
open Rotor.Front.Pair.Compass.Pulse (Word)
open Rotor.Front.Pair.Compass.Queue (launch)
open Spark (tap vacant)
open Spark.Source (program)
open Cadence (Flags)

def stamp (n : Nat) (w : Word) (d : Nat) := period n*Path.elapsed program w d
def point (n : Nat) (w : Word) (d : Nat) := tap (clock n w) d+↑(stamp n w d)

variable (n : Nat) {s : Flags} {b c d k : Nat} {w : Word}

theorem raw (a : live program w (d+1)) :
    let z := clock n w
    let t := Path.elapsed program w d
    let r := state program w d
    z.State r t ∧ z.parse (z.row t) (3*d) r.tape=true ∧
    ∃u,0<u ∧ (∀v,z.RawMove (rawShape program) (z.row t) v ↔ v=u) ∧
      t+u=Path.elapsed program w (d+1) ∧ z.State (CTS.next r) (t+u) :=
  move (c:=clock n w) (literal n w) rfl a

theorem increasing (a : live program w k) (l : d<k) : stamp n w d<stamp n w k :=
  Nat.mul_lt_mul_of_pos_left (Path.earlier (c:=clock n w) (literal n w) rfl a l) (positive n)

theorem launched (a : live program w d) :
    let z := clock n w
    z.parse (z.row (Path.elapsed program w d)) (3*d) (state program w d).tape=true :=
  ((clock n w).parsed (n:=Path.elapsed program w d) (reaches a).2 ..).mpr ⟨rfl,rfl⟩

theorem history (u : 0<n) (h : w.length=size n) (a : live program w d) (p : d≤index n) :
    run (code.row w) (stamp n w d) (point n w d)=true ↔ CTS.halted (state program w d) := by
  have g := (light n w h u p).physical (n:=Path.elapsed program w d) (reaches a).2
  rw [pace] at g
  rw [installed n u h,wrapped]
  exact (iff_of_eq (congrArg (·=true) g)).trans (vacant ..)

theorem clearCell (h : Valid n b s) (l : legal n b c) (p : d<index n) :
    let v := input n b c s
    run (code.row v) (stamp n v d) (point n v d)=false := by
  have a : live program (input n b c s) d := fun k f => earlier n h l k (by omega)
  exact Bool.eq_false_iff.mpr (fun e => earlier n h l _ p
    ((history n (h.positive n) (lengthIn n h (l.bound n h)) a (Nat.le_of_lt p)).mp e))

theorem terminalStamp (h : Valid n b s) (a : good n b c) :
    let v := input n b c s
    stamp n v (index n)=ticks n v :=
  congrArg (period n * ·) (elapsedAt n h a)

theorem terminalPoint (h : Valid n b s) (a : good n b c) :
    let v := input n b c s
    point n v (index n)=pin n v := by
  dsimp only
  rw [point,terminalStamp n h a]
  exact position n _ (lengthIn n h (Nat.le_of_dvd (h.positive n) a.2.2)) (h.positive n)

theorem genuine (h : Valid n b s) (a : good n b c) :
    let v := input n b c s
    let z := clock n v
    let d := index n
    live program v d ∧ CTS.halted (state program v d) ∧
    z.parse (z.row (age n v)) (3*d) []=true ∧
    stamp n v d=ticks n v ∧ point n v d=pin n v ∧ release n v (pin n v)=true := by
  have f := first n h a
  have g := launched n (w:=input n b c s) (d:=index n) f.2
  have r : (state program (input n b c s) (index n)).tape=[] := f.1
  dsimp only at g
  rw [r,elapsedAt n h a] at g
  exact ⟨f.2,f.1,g,terminalStamp n h a,terminalPoint n h a,
    (contact n h (Nat.le_of_dvd (h.positive n) a.2.2)).mpr a.1⟩

end Rule30.ForwardLoom.Fold
