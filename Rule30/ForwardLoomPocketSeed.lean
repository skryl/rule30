import Rule30.ForwardLoomPocket

/-! Finite bit computations at the four taps of the actual raw
Queue clock. The high end is blank, independent of the input. -/
namespace Rule30.ForwardLoom.Spark.Pocket
open Rotor.Front.Pair.Compass.Queue
open Rotor.Front.Pair.Compass.Queue.Flare
open Fast (Clock Top)
open Rotor.Front.Pair.Compass.Pulse (Word)
open Watched.Control.Motion.Vault.Ray (walk)
open Two.Feedback.Five.Watch
open SparseTag.Tide hiding walk
open Column.Heartbeat (pulse lost breaks)
set_option maxRecDepth 4000

def seed := Focus.Path.seed program
def medium := reset seed 3238

theorem seedTail : Focus.origin seed 5 := Focus.room (Fast.raw program)
theorem period : medium.P=8 := rfl

theorem top : Top seed.x (-35) 0xa600000000 := by
  have h : ∀i : Fin 40, seed.x (-35+↑i.val)=(0xa600000000:Nat).testBit i.val := by
    decide +kernel
  intro i
  by_cases l : i<40
  · exact h ⟨i,l⟩
  rw [seedTail.2 _ (by omega)]
  exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show 0xa600000000<2^40 by decide)
    (Nat.pow_le_pow_right (by decide : 0<2) (by omega : 40≤i)))).symm

def offset : Nat → Nat
  | 0 => 28
  | 1 => 13
  | 2 => 8
  | _ => 0

def port (i : Nat) : Int := -35+↑(offset i)
def initial (i : Nat) := 0xa600000000 >>> offset i

theorem origin (i : Nat) : Top seed.x (port i) (initial i) := top.higher _

private theorem join (x m n : Nat) : walk (walk x m) n=walk x (m+n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [walk,ih,Nat.add_succ,walk]

def fast (x : Nat) : Nat → Nat
  | 0 => x
  | n+1 => fast (walk x 1) n

theorem compute (x n : Nat) : walk x n=fast x n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [fast,←ih,join,Nat.add_comm 1]

set_option maxRecDepth 8000
set_option maxHeartbeats 12000000

private theorem right :
    ∀i : Fin 4, fast (initial i.val) (8*2^(rank i.val))=initial i.val ^^^ 1 := by
  decide +kernel

theorem resetTap (c : Clock) (n j : Nat) : (reset c n).tap j=c.tap j :=
  Focus.location c n j

theorem resetRow (c : Clock) (n t : Nat) : (reset c n).row t=c.row (n+t) :=
  Focus.aged c n t

theorem location (i : Nat) (h : i≤3) : tap medium i=port i := by
  have l : walk (initial i) (8*2^(rank i))=initial i ^^^ 1 :=
    (compute ..).trans (right ⟨i,by omega⟩)
  rw [tap,medium,resetTap]
  exact seed.locate (origin i) (rank i) l

theorem signal (i n : Nat) (h : i≤3) :
    medium.row n (tap medium i)=(walk (initial i) (8*(3238+n))).testBit 0 := by
  rw [location _ h]
  have a : medium.row n=seed.row (3238+n) := resetRow seed 3238 n
  have f := (origin i).run (8*(3238+n)) 0
  rw [Int.natCast_zero,Int.add_zero] at f
  rw [a];exact f

end Rule30.ForwardLoom.Spark.Pocket
