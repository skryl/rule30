import Rule30.DrumMirrorActive
import Rule30.PulseCycle

/-! A single common western tail for both phases. One full block
restores this tail and advances the internal state. -/
namespace Rule30.DrumMirror.Active
open Rail (Held copies code shift)
open Recurrent (frame frame_add frame_zero translate)
open Rotor.Front.Pulse (eventuallyRepeats half_period)
set_option Elab.async false
set_option maxHeartbeats 4000000

def west : Row := fun i => code (copies commands (-i).toNat) i

def base (b : Bool) (tail : Row) : Row := fun i =>
  if i<0 then west i else if i<11 then (word b).testBit i.toNat else tail (i-3)

def row (b : Bool) (tail : Row) := shift (base b tail) (-3)

def state (b : Bool) : Nat → Bool
  | 0 => b
  | k+1 => !(state b k)

def stage (b : Bool) (tail : Row) (k : Nat) := frame (base b tail) (3*k)

def Live (x : Row) (b : Bool) := ∀ n, Held x (copies commands n) 11 (word b)

variable {x : Row} {b : Bool}

theorem size (n : Nat) : (copies commands n).length=3*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [copies,List.length_append,ih,show commands.length=3 by rfl]
    omega

theorem supply (n : Nat) : Rail.Tape west (copies commands n) := by
  intro i lo hi
  let m := (-i).toNat
  have a := Rail.Infinite.fixed (copies commands n) (copies commands m) i lo hi
  have d := Rail.Infinite.fixed (copies commands m) (copies commands n) i
    (by rw [size];unfold m;omega) hi
  rw [← Rail.splitCopies] at a d
  rw [Nat.add_comm m n] at d
  exact d.symm.trans a

theorem live (b : Bool) (tail : Row) : Live (base b tail) b := by
  intro n
  constructor
  · intro i lo hi
    rw [base,if_pos hi]
    exact supply n i lo hi
  intro i l
  rw [base,if_neg (by omega),if_pos (by omega),Int.zero_add,show (i:Int).toNat=i by omega]

theorem Live.first (h : Live x b) : Held x (commands++[]) 11 (word b) := h 1

theorem Live.advance (h : Live x b) : Live (frame x 3) (!b) :=
  fun n => next (h (n+1))

theorem Live.left (h : Live x b) (i : Int) (hi : i<0) : x i=west i :=
  (h (-i).toNat).tape i (by rw [size];omega) hi

theorem every (b : Bool) (tail : Row) (k : Nat) :
    Live (stage b tail k) (state b k) := by
  induction k with
  | zero =>
    rw [stage,Nat.mul_zero,frame_zero,state]
    exact live _ _
  | succ k ih =>
    rw [stage,Nat.mul_succ,frame_add,state]
    exact ih.advance

theorem common (a b : Bool) (x y : Row) (i : Int) (l : i < -3) :
    row a x i=row b y i := by
  rw [row,shift,base,if_pos (by omega),row,shift,base,if_pos (by omega)]

theorem exterior (b : Bool) (tail : Row) (i : Int) (l : 8≤i) : row b tail i=tail i := by
  rw [row,shift,base,if_neg (by omega),if_neg (by omega),show i- -3-3=i by omega]

theorem periodic (b : Bool) (tail : Row) : eventuallyRepeats (row b tail) := by
  apply half_period 39 0 57 (-60) (by decide)
  intro i l
  have e := (every b tail 1).left (i+60) (by omega)
  rw [Ruler.frame,row,Rail.shifted,Ruler.frame,run,shift,base,if_pos (by omega)]
  rw [stage,frame] at e
  rw [show i+↑(39:Nat)- -3=i+60-6*↑(3*1:Nat) by omega,
    show i+↑(57:Nat)+↑(0:Nat)- -3=i+60 by omega]
  exact e

theorem coordinates (b : Bool) (tail : Row) (k : Nat) (i : Int) :
    stage b tail k i=run (row b tail) (39*k) (i-3-18*(k:Int)) := by
  rw [stage,frame,row,Rail.shifted]
  congr 1 <;> omega

theorem after (b : Bool) (tail : Row) (k t : Nat) (i : Int) :
    run (stage b tail k) t i=run (row b tail) (39*k+t) (i-3-18*(k:Int)) := by
  unfold stage frame
  rw [translate,← run_add,row,Rail.shifted]
  congr 1 <;> omega

end Rule30.DrumMirror.Active
