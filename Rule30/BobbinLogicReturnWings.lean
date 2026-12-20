import Rule30.BobbinLogicReturnWeightedScale

/-! A recurrent pair of growing registers. The interior regenerates
itself under the same six incoming phases. A separate right hand
clock must turn those phases into their one-place rotation. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Wings
open Action (act below rep)
open Drift (Sends)
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 2400000

def H : Tape := [1,2,2,4,2,0]
def A : Tape := [2,3,3,4,1,3,4,3,4,4,0,2,4,0,3,4,0,0,1,0,1,0,1,3,4,1,2,4,0,2,3,0,1,0,1,0,1,0,3,4,4,0]

def K : Tape := [4,0,1,4,1,4]
def B : Tape := [0,2,3,0,2,1,1,3,2,3,4,0,2,4,0,3,4,0,2,4,0,4,4,1,0,1,0,1,3,4,3,0,1,1,2,1,2,4,1,2,4,1,2,0,0,2,3,3,4,3,2,3,2,1,3,2,3,3,4,1,0,4,0,1,2,1,2,3,2,3,4,3,3,1,2,1,2,3,0,2,3,1,3,1,3,2,3,3,4,3,1,2,3,0,1,1,2,2,1,1,2,4,0,4,0,4,0]

def L : Tape := [4,2,0,1,2,2]
def C : Tape := [4,0,1,4,0,1,2,3,2,3,2,0,0,3,4,0,1,3,0,4,0,1,0,4,4,4,1,0,2,3,1,2,1,2,1]

def J : Tape := [4,1,4,4,0,1]
def D : Tape := [3,4,4,4,3,3,0,1,2,1,0,1,2,3,0,1,2,3,1,2,0,1,3,4,0,3,0,0,4,0,4,0,4,0,2,3,1,1,2,3,2,3,0,1,2,3,0,1,2,3,2,3,2,3,0,1,2,3,0,3,4,1,2,4,0,2,2,4,4,3,4,2,4,3,3,3,4,0,4,0,4,0,2,3,3,4,0,2,4,0,2,4,0,4,0,3,3,4,0,4,0,3,4,0,0,1,3,0,1,1,2,4,1,2,2,3,0]

def registers (m n : Nat) : Tape := A ++ Reel.ticks 1 m ++ B ++ C ++ Reel.ticks 2 n ++ D

theorem a : Sends H A K A := by apply Reel.sound;decide +kernel
theorem b : Sends K B L (Reel.ticks 1 3 ++ B) := by apply Reel.sound;decide +kernel
theorem c : Sends L C J C := by apply Reel.sound;decide +kernel
theorem d : Sends J D H (Reel.ticks 2 3 ++ D) := by apply Reel.sound;decide +kernel

theorem first (m : Nat) : Sends K (Reel.ticks 1 m) K (Reel.ticks 1 m) :=
  Reel.copies (by apply Reel.sound;decide +kernel) m

theorem second (n : Nat) : Sends J (Reel.ticks 2 n) J (Reel.ticks 2 n) :=
  Reel.copies (by apply Reel.sound;decide +kernel) n

theorem advance (m n : Nat) : Sends H (registers m n) H (registers (m+3) (n+3)) := by
  have e := ((((a.join (first m)).join b).join c).join (second n)).join d
  simpa only [registers,Reel.ticks_add,List.append_assoc] using e

theorem iterate (m n k : Nat) :
    Sends (rep H k) (registers m n) (rep H k) (registers (m+3*k) (n+3*k)) := by
  induction k generalizing m n with
  | zero =>
    rw [Nat.mul_zero,Nat.add_zero,Nat.add_zero]
    exact ⟨rfl,rfl⟩
  | succ k ih =>
    have e := (advance m n).thenRun (ih (m+3) (n+3))
    rw [rep,show m+3*(k+1)=m+3+3*k by omega,show n+3*(k+1)=n+3+3*k by omega]
    exact e

theorem length (m n : Nat) : (registers m n).length=301+m+n := by
  simp only [registers,List.length_append,Reel.ticks_size]
  rw [show A.length=42 from rfl,show B.length=107 from rfl,show C.length=35 from rfl,
      show D.length=117 from rfl]
  omega

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Wings
