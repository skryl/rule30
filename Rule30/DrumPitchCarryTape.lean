import Rule30.DrumPitchCarryBlock

/-! An arbitrary fixed script (r,t) of output phase and carry-toggle choices. Each finite prefix of the west half-line is independent of both payload bits. -/
namespace Rule30.DrumPitch.Carry
open Packet Plan.Packed
open Recurrent (frame frame_add frame_zero toggle)
open DrumMirror.Rail (Held copies check shift shifted)
open Two.Feedback.Control.Dense (safe)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

open DrumMirror.Rail (code Tape)

abbrev Policy := Nat → Bool × Bool

def tape (p : Policy) (n j : Nat) : Nat → List Nat
  | 0 => []
  | m+1 => script n (p j).1 (p j).2++tape p n (j+1) m

def west (p : Policy) (n j : Nat) : Row := fun i => code (tape p n j (-i).toNat) i

def base (p : Policy) (n : Nat) (q b : Bool) (tail : Row) : Row := fun i =>
  if i<0 then west p n 0 i else if i<20 then (feed q b).testBit i.toNat else tail (i-12)

def row (p : Policy) (n : Nat) (q b : Bool) (tail : Row) := shift (base p n q b tail) (-12)

def Live (p : Policy) (n j : Nat) (x : Row) (q b : Bool) :=
  ∀m,Held x (tape p n j m) 20 (feed q b)

theorem enough (p : Policy) (n j m : Nat) : m≤(tape p n j m).length := by
  induction m generalizing j with
  | zero => omega
  | succ m ih =>
    rw [tape,List.length_append,total,span]
    have := ih (j+1)
    omega

theorem splitTape (p : Policy) (n j m k : Nat) :
    tape p n j (m+k)=tape p n j m++tape p n (j+m) k := by
  induction m generalizing j with
  | zero => simp [tape]
  | succ m ih =>
    rw [Nat.succ_add,tape,tape,ih,List.append_assoc,show j+1+m=j+(m+1) by omega]

theorem supply (p : Policy) (n j m : Nat) : Tape (west p n j) (tape p n j m) := by
  intro i lo hi
  let k := (-i).toNat
  have a := DrumMirror.Rail.Infinite.fixed (tape p n j m) (tape p n (j+m) k) i lo hi
  have d := DrumMirror.Rail.Infinite.fixed (tape p n j k) (tape p n (j+k) m) i
    (by have z := enough p n j k;unfold k at *;omega) hi
  rw [← splitTape] at a d
  rw [Nat.add_comm k m] at d
  exact d.symm.trans a

theorem live (p : Policy) (n : Nat) (q b : Bool) (tail : Row) :
    Live p n 0 (base p n q b tail) q b := by
  intro m
  constructor
  · intro i lo hi
    rw [base,if_pos hi]
    exact supply p n 0 m i lo hi
  intro i l
  rw [base,if_neg (by omega),if_pos (by omega),Int.zero_add,show (i:Int).toNat=i by omega]

theorem singleBit (p : Policy) (n : Nat) (q : Bool) (tail : Row) (i : Int) (l : i≠-1) :
    row p n q false tail i=row p n q true tail i := by
  rw [row,shift,row,shift,base,base]
  split
  · rfl
  split
  · exact singleSite q ⟨(i- -12).toNat,by omega⟩ (by change (i- -12).toNat≠11;omega)
  rfl

theorem exterior (p : Policy) (n : Nat) (q b : Bool) (tail : Row) (i : Int) (l : 8≤i) :
    row p n q b tail i=tail i := by
  rw [row,shift,base,if_neg (by omega),if_neg (by omega),show i- -12-12=i by omega]

theorem common (p : Policy) (n : Nat) (q b : Bool) (tail : Row) (i : Int) (l : i< -12) :
    row p n q b tail i=west p n 0 (i+12) := by
  rw [row,shift,base,if_pos (by omega),show i- -12=i+12 by omega]

end Rule30.DrumPitch.Carry
