import Rule30.TrackUniformPack

namespace Rule30.TrackUniform
open DoubleRelay.Bobbin.Track
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass.Queue
open HiddenTile.Ivy.Fifo (Word line cursor)
open ForwardLoom.Spur
open Latch (table)
open TrackTriplet (init first moment arm samples stream rest arrival pulses)
open TrackChime (adjust)
open TrackOrigin (board literal)
open Walker (Hands)
set_option Elab.async false

variable {P w u v : Word} {i j k d m n : Nat} {b : Bool} {H : Prop}

/-- Full retries preserve the bit, while 35 retries preserve the phase.
This delay ensures even successive read sites move strictly east. -/
def retry (i : Nat) := 2^(3*i+2)*35

theorem delay (i : Nat) : retry i=140*2^(3*i) := by
  rw [retry,Nat.pow_add,show 2^2=4 from rfl]
  omega

/-- The data used by the observer before the first sample are fixed
by the finite input. No command history is precomputed. -/
def due (P w : Word) (i : Nat) (a : Hands) :=
  (gate P w).P * (first w + a.elapsed + skip (3*i) false + retry i) + 1

def look (P w : Word) (x : Row) (i : Nat) (a : Hands) :=
  let t := due P w i a
  run x t ((gate P w).tap (3*i+1) + (t:Int))

def schedule (P w : Word) (x : Row) : Nat → Hands
  | 0 => ⟨0,3*(init w).length⟩
  | i+1 =>
    let a := schedule P w x i
    Walker.advance (table P) i a (look P w x i a)

def tick (P w : Word) (i : Nat) := due P w i (schedule P w (row P w) i)
def pin (P w : Word) (i : Nat) := (gate P w).tap (3*i+1) + (tick P w i:Int)
def bit (P w : Word) (i : Nat) := run (row P w) (tick P w i) (pin P w i)

theorem capture (h : Latch.Emitter P w H) (i : Nat) :
    look P w (row P w) i (arm P w i)=stream P w i := by
  have f : first w + (arm P w i).elapsed=launch (3*i) (rest P w i) :=
    (Walker.follows (table P) (init w) i (h.ongoing i)).1
  have e : row P w=(gate P w).e.seed := TrackOrigin.literalRow _ _
  rw [look,e,due,f]
  change Ruler.frame _ _ _=_
  rw [←(gate P w).fromSeed]
  rw [retry,(gate P w).periodic _ _ _ _ ((gate P w).decreasing (by omega))]
  apply Bool.eq_iff_iff.mpr
  rw [Lamp.head]
  change (rest P w i).head?=some true ↔ (rest P w i).headD false=true
  cases rest P w i <;> simp

theorem follows (h : Latch.Emitter P w H) (i : Nat) :
    schedule P w (row P w) i=arm P w i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [schedule]
    rw [ih,capture h,←TrackTriplet.valid h]
    rfl

theorem read (h : Latch.Emitter P w H) (i : Nat) :
    bit P w i=samples P w i := by
  change look P w (row P w) i (schedule P w (row P w) i)=_
  rw [follows h,capture h,TrackTriplet.valid h]

theorem date (h : Latch.Emitter P w H) (i : Nat) :
    tick P w i=(gate P w).P * (first w+moment P w i+retry i)+1 := by
  rw [tick,follows h,due,moment,Nat.add_assoc (first w) (arm P w i).elapsed]

theorem ordered (h : Latch.Emitter P w H) (e : i<j) : tick P w i<tick P w j := by
  rw [date h,date h]
  exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left
    (Nat.add_lt_add_of_lt_of_le (Nat.add_lt_add_left (TrackTriplet.increasing P w e) _)
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega)))) ((gate P w).e.positive _)) _

end Rule30.TrackUniform
