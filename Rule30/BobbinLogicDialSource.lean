import Rule30.BobbinLogicDialPad

/-! Five independently chosen successor FIFO states, without any promise
on the selector. Delivery on the unedited original binary tag system. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Reel.Dial
open HiddenTile.Ivy.Fifo (Word line)
open Drift (Sends flat)
set_option Elab.async false

abbrev Menu := Digit → State

def command (c : Menu) : Rows := fun p => Fifo.steer 3 (c p).write (c p).ones

def width (u : Rows) :=
  (u 0).length + (u 1).length + (u 2).length + (u 3).length + (u 4).length

theorem fits (u : Rows) (p : Digit) : (u p).length ≤ width u := by
  have h : ∀ p : Digit, p=0 ∨ p=1 ∨ p=2 ∨ p=3 ∨ p=4 := by decide
  unfold width
  rcases h p with rfl|rfl|rfl|rfl|rfl <;> omega

def table (c : Menu) : Form :=
  .join (constant [3,3,3,3]) (stream (width (command c)) (command c))

theorem deliver (c : Menu) (N : Nat) :
    turns ⟨4,material N (table c)⟩ 35 = c (phase N) := by
  have a := (constant_ok [3,3,3,3] N).join (stream_ok (width (command c)) (command c) N)
  have b : Sends [4,3,3] [3,3,3,3] [3,3,3] [] := by apply sound; decide +kernel
  have h := b.join (pad_ok (fits (command c) (phase N)))
  rw [List.nil_append] at h
  have v : Sends (flat 31 ++ [4,3,3]) (material N (table c)) (flat 31 ++ [3,3,3])
      (middle (command c (phase N))) := a.thenRun h
  have s : turns ⟨4,material N (table c)⟩ 34 = ⟨3,middle (command c (phase N))⟩ := by
    rw [show 34 = (flat 31 ++ [4,3,3]).length by rfl,
      Scale.closes (a:=material N (table c)) (q:=3) (by rw [v.1]; rfl),v.2]
  rw [show 35 = 34+1 by rfl,turns,s]
  exact Exact.unlock 3 _

/-- Only literal copies of the independent unary inputs are installed.
The number of copies is determined by the menu. -/
def tape (r : Nat) (c : Menu) (m n : Nat) := install r m n (table c)
def input (r : Nat) (c : Menu) (m n : Nat) := Spool.input (tape r c m n)

theorem choose (r : Nat) (c : Menu) (m n : Nat) :
    turns ⟨4,tape r c m n⟩ (6*r+84) = c (phase (total r m n)) := by
  rw [show 6*r+84 = 6*r+49+35 by omega,tape,turns.add,compiled,deliver]

theorem rawChoice (r : Nat) (c : Menu) (m n : Nat) :
    Spool.tape (input r c m n) (6*r+84) = c (phase (total r m n)) := by
  rw [input,Spool.launch,choose]

theorem continues (r : Nat) (c : Menu) (m n k : Nat) :
    Spool.tape (input r c m n) (6*r+84+k) = turns (c (phase (total r m n))) k := by
  rw [input,Spool.launch,turns.add,choose]

theorem exhausted (r : Nat) (c : Menu) (m n : Nat) :
    (∃ t, line source (input r c m n) t = []) ↔ drains (c (phase (total r m n))) := by
  rw [halt,Depth.drop _ (2+(6*r+84)),←exact]
  exact iff_of_eq (congrArg drains (rawChoice ..))

end Rule30.ForwardLoom.Bobbin.Fifo.Reel.Dial
