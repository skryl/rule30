import Rule30.DrumPitchShadowRoute

/-! An input-independent script chooses a number of waiting slots for each pulse. Each initial cell needs only a finite prefix of that script. -/
namespace Rule30.DrumPitch.Carry.Shadow
open Packet Plan.Packed
open Recurrent (frame frame_add frame_zero toggle)
open DrumMirror.Rail (Held copies check shift shifted)
open Two.Feedback.Control.Dense (safe)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

open DrumMirror.Rail (code Tape)

abbrev Delay := Nat → Nat

def tape (p : Policy) (w : Delay) (n j : Nat) : Nat → List Nat
  | 0 => []
  | m+1 => routeWord n (w j) (p j).1 (p j).2++tape p w n (j+1) m

def west (p : Policy) (w : Delay) (n j : Nat) : Row := fun i => code (tape p w n j (-i).toNat) i

def base (p : Policy) (w : Delay) (n : Nat) (q b : Bool) (tail : Row) : Row := fun i =>
  if i<0 then west p w n 0 i else if i<20 then (feed q b).testBit i.toNat else tail (i-12)

def row (p : Policy) (w : Delay) (n : Nat) (q b : Bool) (tail : Row) :=
  shift (base p w n q b tail) (-12)

def Fresh (p : Policy) (w : Delay) (n j : Nat) (x : Row) (q b : Bool) :=
  ∀m,Held x (tape p w n j m) 20 (feed q b)

def index (w : Delay) : Nat → Nat
  | 0 => 0
  | j+1 => index w j+(w j+2)

def beginAt (n : Nat) (w : Delay) (j : Nat) := blocks n*index w j

theorem positive (n d : Nat) : 0<length n d := Nat.mul_pos (by unfold blocks;omega) (by omega)

theorem grows (n : Nat) (w : Delay) (j : Nat) :
    beginAt n w (j+1)=beginAt n w j+length n (w j) := by
  rw [beginAt,index,Nat.mul_add];rfl

theorem enough (p : Policy) (w : Delay) (n j m : Nat) : m≤(tape p w n j m).length := by
  induction m generalizing j with
  | zero => omega
  | succ m ih =>
    rw [tape,List.length_append,total]
    have := ih (j+1)
    have := positive n (w j)
    omega

theorem splitTape (p : Policy) (w : Delay) (n j m k : Nat) :
    tape p w n j (m+k)=tape p w n j m++tape p w n (j+m) k := by
  induction m generalizing j with
  | zero => simp [tape]
  | succ m ih =>
    rw [Nat.succ_add,tape,tape,ih,List.append_assoc,show j+1+m=j+(m+1) by omega]

theorem supply (p : Policy) (w : Delay) (n j m : Nat) : Tape (west p w n j) (tape p w n j m) := by
  intro i lo hi
  let k := (-i).toNat
  have a := DrumMirror.Rail.Infinite.fixed (tape p w n j m) (tape p w n (j+m) k) i lo hi
  have d := DrumMirror.Rail.Infinite.fixed (tape p w n j k) (tape p w n (j+k) m) i
    (by have z := enough p w n j k;unfold k at *;omega) hi
  rw [← splitTape] at a d
  rw [Nat.add_comm k m] at d
  exact d.symm.trans a

theorem ready (p : Policy) (w : Delay) (n : Nat) (q b : Bool) (tail : Row) :
    Fresh p w n 0 (base p w n q b tail) q b := by
  intro m
  constructor
  · intro i lo hi
    rw [base,if_pos hi]
    exact supply p w n 0 m i lo hi
  intro i l
  rw [base,if_neg (by omega),if_pos (by omega),Int.zero_add,show (i:Int).toNat=i by omega]

theorem exterior (p : Policy) (w : Delay) (n : Nat) (q b : Bool) (tail : Row) (i : Int) (l : 8≤i) :
    row p w n q b tail i=tail i := by
  rw [row,shift,base,if_neg (by omega),if_neg (by omega),show i- -12-12=i by omega]

theorem common (p : Policy) (w : Delay) (n : Nat) (q b : Bool) (tail : Row) (i : Int) (l : i< -12) :
    row p w n q b tail i=west p w n 0 (i+12) := by
  rw [row,shift,base,if_pos (by omega),show i- -12=i+12 by omega]

end Rule30.DrumPitch.Carry.Shadow
