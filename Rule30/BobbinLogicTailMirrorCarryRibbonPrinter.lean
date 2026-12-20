import Rule30.BobbinLogicTailMirrorCarryRibbonRun

/-! A seventeen-digit terminal regenerates itself and prints one new
age cell. Every old cell gains one at the same time. Two passes append
two consecutive age cells and advance every older one by two. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Mirror.Carry.Ribbon.Printer
open Drift (Sends)
open Action (rep)
set_option Elab.async false
set_option maxHeartbeats 600000
set_option maxRecDepth 16000

def feed : Tape := [0,1,0,0,4,4,4,0,4]
def exit : Tape := [3,4,0,4,2,1,2,4,4]
def seed : Tape := [2,1,3,4,3,3,4,4,1,0,4,1,4,1,0,1,2]

def cell (a : Nat) : Tape := List.replicate a 0 ++ [1]
def block (xs : List Nat) := xs.flatMap cell
def shift (xs : List Nat) (n : Nat) := xs.map (·+n)
def ages : Nat → List Nat
  | 0 => []
  | n+1 => (n+2)::ages n

theorem unit : Sends feed [0] feed [0] := by apply Reel.sound;decide +kernel
theorem tag : Sends feed [1] feed [0,1] := by apply Reel.sound;decide +kernel
theorem renew : Sends feed seed exit (cell 2++seed) := by apply Reel.sound;decide +kernel

theorem tick (a : Nat) : Sends feed (cell a) feed (cell (a+1)) := by
  induction a with
  | zero => exact tag
  | succ a ih =>
    rw [cell,List.replicate_succ,cell,List.replicate_succ]
    exact unit.join ih

theorem grow (xs : List Nat) : Sends feed (block xs) feed (block (shift xs 1)) := by
  induction xs with
  | nil => exact Sends.empty _
  | cons a xs ih => exact (tick a).join ih

theorem once (xs : List Nat) :
    Sends feed (block xs++seed) exit (block (shift xs 1++[2])++seed) := by
  have h := (grow xs).join renew
  simpa only [block,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
    List.append_nil,List.append_assoc] using h

theorem twice (xs : List Nat) :
    Sends (feed++feed) (block xs++seed) (exit++exit)
      (block (xs.map (·+2)++[3,2])++seed) := by
  simpa only [shift,List.map_append,List.map_cons,List.map_nil,List.map_map,
    Function.comp_def,List.append_assoc,List.singleton_append] using
    (once xs).thenRun (once (shift xs 1++[2]))

theorem move (n : Nat) : shift (ages n) 1++[2]=ages (n+1) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (List.cons (n+3)) ih

theorem steps (xs : List Nat) (n : Nat) :
    Sends (rep feed n) (block xs++seed) (rep exit n)
      (block (shift xs n++ages n)++seed) := by
  induction n with
  | zero =>
    simp [shift,ages,rep]
    exact ⟨rfl,rfl⟩
  | succ n ih =>
    have h := ih.thenRun (once (shift xs n++ages n))
    have next (z : Tape) : rep z n++z=rep z (n+1) := by
      have one : rep z 1=z := List.append_nil z
      exact ((congrArg (List.append (rep z n)) one.symm).trans (rep.add z n 1).symm)
    rw [next feed,next exit] at h
    rw [show shift (shift xs n++ages n) 1=shift xs (n+1)++shift (ages n) 1 by
      simp [shift,List.map_map,Function.comp_def,Nat.add_assoc],
      List.append_assoc,move] at h
    exact h

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Mirror.Carry.Ribbon.Printer
