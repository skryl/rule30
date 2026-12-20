import Rule30.BobbinLogicReturnCallsBus

/-!
Multiply the second stack during a pop of the first. The first six
sweeps carry the selected bit through any number of stored units.
The remaining sweeps push one base-five place per group of 37.
-/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail
open Drift (Sends)
set_option Elab.async false
set_option maxRecDepth 12000

def idle (n : Nat) : Tape := List.replicate n 1

theorem fixed (n : Nat) : Sends (idle n) [2] (idle n) [2] := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    have h : Sends [1] [2] [1] [2] := ⟨rfl,rfl⟩
    exact h.thenRun ih

def jump : Tape := [3] ++ (Scale.route .push).dropLast ++ [2]

theorem five : Sends jump [2] jump (Reel.ticks 2 5) := by
  apply Reel.sound
  decide +kernel

def shifts : Nat → Tape
  | 0 => []
  | k+1 => shifts k ++ jump

theorem scaled (n : Nat) : Sends (shifts n) [2] (shifts n) (Reel.ticks 2 (5^n)) := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    rw [shifts,Nat.pow_succ,Nat.mul_comm, Reel.ticks,Action.rep.mul]
    exact ih.thenRun (Scale.copies five (5^n))

theorem width (n : Nat) : (shifts n).length = 37*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [shifts,List.length_append,ih,Nat.mul_succ]
    rfl

/-- Reserve two digit positions in the initial 81 sweeps and q extra
positions after them. Padding evens out the two possible branches. -/
def window (q n : Nat) := shifts n ++ idle (75+37*q-37*n)

theorem fits {q n : Nat} (h : n ≤ q+2) : (window q n).length = 75+37*q := by
  rw [window,List.length_append,width,idle,List.length_replicate]
  omega

def path (b : Bool) (q n : Nat) := Memory.pulse b ++ window q n

theorem step (b : Bool) (q n : Nat) : Sends (path b q n) [2] (path b q n) (Reel.ticks 2 (5^n)) := by
  have a : Sends (Memory.pulse b) [2] (Memory.pulse b) [2] := by cases b <;> exact ⟨rfl,rfl⟩
  have t := (scaled n).thenRun (Reel.copies (fixed (75+37*q-37*n)) (5^n))
  exact a.thenRun t

theorem pushes (b : Bool) (q n m : Nat) :
    Sends (path b q n) (Reel.ticks 2 m) (path b q n) (Reel.ticks 2 (5^n*m)) := by
  rw [Reel.ticks,Reel.ticks,Action.rep.mul]
  exact Scale.copies (step b q n) m

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail
