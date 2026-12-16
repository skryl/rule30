import Rule30.TrackOriginBoard

namespace Rule30.TrackOrigin
open Rotor.Front.Pair.Compass.Queue
open HiddenTile.Ivy.Fifo (Word line)
open ForwardLoom.Spur
open DoubleRelay.Bobbin.Track hiding frame
open DoubleRelay.Bobbin
open Ruler (frame)
set_option Elab.async false

variable {p : CTS.Program} {u v w P : Word} {k i j s t n : Nat} {d : Int}

open Rotor.Front.Pair.Compass
open Walker (Hands advance)

/-- Recover the reference panel using the header length only. -/
def reference (m : Nat) (x : Row) : Panel := Chime.clocked m x
def size (p : CTS.Program) (m : Nat) := m+(data p).length+1

theorem identified (p : CTS.Program) (w : Word) :
    reference (size p w.length) ((encoding p).row w)=board p w := by
  have a : size p w.length=(tag p w).length := by simp [size,tag]
  rw [a,installed,reference,Chime.clocked,Panel.deck,stored]
  rfl

def sample (q : Panel) (x : Row) (k : Nat) (s : Hands) : Bool :=
  q.after x (s.elapsed+skip (3*k) false) (q.tap (3*k+1))

def hands (p : CTS.Program) (m : Nat) (x : Row) : Nat → Hands
  | 0 => ⟨0,3*m⟩
  | k+1 =>
    let s := hands p m x k
    advance p k s (sample (reference (size p m) x) x k s)

def pulse (p : CTS.Program) (m : Nat) (x : Row) (k : Nat) :=
  (reference (size p m) x).P * ((hands p m x k).elapsed+skip (3*k) false)

def site (p : CTS.Program) (m : Nat) (x : Row) (k : Nat) :=
  (reference (size p m) x).tap (3*k+1)+(pulse p m x k:Int)

variable (p : CTS.Program) (w : Word)
abbrev source := (encoding p).row w
abbrev earlier := (code p).row w

theorem read (h : line p w k≠[]) :
    sample (reference (size p w.length) (source p w)) (source p w) k
      (Walker.hands p w.length (earlier p w) k) = heads p w k := by
  have e := (Walker.follows p w k h).1
  unfold source earlier
  rw [identified,installed,sample,Panel.deck,Panel.clock,←Nat.add_assoc,e]
  apply Bool.eq_iff_iff.mpr
  rw [Lamp.head,heads]
  cases line p w k with
  | nil => simp
  | cons b t => simp

theorem agrees (h : line p w k≠[]) :
    hands p w.length (source p w) k=Walker.hands p w.length (earlier p w) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have a : line p w k≠[] := by
      intro z
      apply h
      rw [HiddenTile.Ivy.Fifo.tick,z]
      rfl
    rw [hands,Walker.hands]
    rw [ih a,read _ _ a]
    have b := Walker.true_bit p w k a
    change Walker.sample p (earlier p w) k _=_ at b
    rw [b]

theorem cell (h : line p w k≠[]) :
    run (source p w) (pulse p w.length (source p w) k)
      (site p w.length (source p w) k)=heads p w k := by
  have r := read p w h
  rw [←agrees p w h] at r
  exact r

end Rule30.TrackOrigin
