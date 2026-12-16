import Rule30.PentaDelayWord

/-! A last 39-tick segment delivers to the early input at the correct displacement. The eight cells to its right form exactly the phase-2 packet in both cases. The western continuation is a separate condition. -/
namespace Rule30.Penta.Delay
open Rule30.Two.Feedback
open Five (Live Held packet load act eval compose)
open Five.Dwell (profile)
open Print (stepBy pulse)
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
variable {x y : Row} {s : Digit} {b : Bool} {u v : Word}

open Packet (Has)
open Stride (parse elapsed checkSteps)
open Plan.Packed (join)

def tip : Nat := 0x2d9aa99dd077abc
def endRow : Row := fun i => if i< -58 then profile i else tip.testBit (i+58).toNat
def path (b : Bool) := parse (if b then "313133333313333" else "113333333331333")
def result (b : Bool) := join 1 1 b.toNat (packet 2)

private theorem check (b : Bool) :
    elapsed (path b)=39 ∧
    checkSteps (result b) 9 66 (join 1 58 tip (packet (phase b))) (path b)=true := by
  cases b <;> decide +kernel

theorem exitWord (h : Held x endRow (phase b)) :
    Has (run x 39) (-19) 9 (result b) := by
  have a : Has x (-58) 58 tip := by
    intro i l
    rw [h.base _ (by omega),endRow,if_neg (by omega),show (-58+(i:Int)+58).toNat=i by omega]
  have g : Has x (-58) 66 (join 1 58 tip (packet (phase b))) := a.append h.data
  have f := Stride.sound g (check b).2
  rw [(check b).1] at f
  exact f

def AtPort (x : Row) (b : Bool) := x (-1)=b ∧ Has x 0 8 (packet 2)
theorem exit (h : Held x endRow (phase b)) : AtPort (stepBy x 1) b := by
  have g := exitWord h
  have a : Has (stepBy x 1) (-1) (1+8) (join 1 1 b.toNat (packet 2)) := by
    intro i l
    rw [routed,show -1+(i:Int)-18*↑(1:Nat)= -19+i by omega]
    exact g i l
  obtain ⟨f,e⟩ := a.split
  have d : b.toNat.testBit 0=stepBy x 1 (-1) := f 0 (by decide)
  exact ⟨d.symm.trans (by cases b <;> rfl),e⟩

theorem wait (k : Nat) (h : Live x (span k) endRow (phase b)) :
    AtPort (stepBy x (6+k)) b := by
  have g : Live x (span k ++ []) endRow (phase b) := by simpa using h
  rw [show 6+k=5+k+1 by omega,Print.split]
  exact exit (carry k g)

theorem assigned (k : Nat) (h : Live x (span k) endRow (phase b)) (c : Bool) :
    AtPort (stepBy (resume x c) (5+k)) c := by
  have g : Live x (span k ++ []) endRow (phase b) := by simpa using h
  rw [show 5+k=4+k+1 by omega,Print.split]
  exact exit (store k g c)

end Rule30.Penta.Delay
