import Rule30.BobbinLogicReturnCyclerBud

/-! A conditionally self-copying tester. The same 35-high word
holds or doubles without any divisibility constraint on the number
of copies. The entire incoming history is preserved in each case. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Doubler
open Action (rep)
open Drift (Sends)
set_option Elab.async false
set_option maxRecDepth 32000
set_option maxHeartbeats 12000000

def sample : Tape := [2,2,2,2,2]
def unit : Tape := sample++[3]
def gate : Tape := rep unit 5 ++ sample
def route : Tape := [4,4,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,3,0,3,0,4,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4]
def path (i : Digit) : Tape := i::(route++[0])

theorem analyze (i : Digit) : Sends (path i) sample (path i)
    (if i=4 then gate else []) := by
  apply Reel.sound
  decide +revert +kernel

theorem pass (i : Digit) :
    Sends (path i) unit (path (i+1)) (if i=4 then gate else []) := by
  have a : Sends (path i) [3] (path (i+1)) [] :=
    (Sends.row (show send i [3]=⟨i+1,[]⟩ from rfl)).thenRun (Sends.empty _)
  have b := (analyze i).join a
  rwa [List.append_nil] at b

theorem ring (i : Digit) : Sends (path i) (rep unit 5) (path i) gate := by
  have a := (pass i).join ((pass (i+1)).join ((pass (i+1+1)).join
    ((pass (i+1+1+1)).join (pass (i+1+1+1+1)))))
  have e : i+1+1+1+1+1=i := (by decide +kernel : ∀ j : Digit, j+1+1+1+1+1=j) i
  rw [e] at a
  rcases (show ∀ j : Digit, j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 by decide) i with
    rfl|rfl|rfl|rfl|rfl <;> exact a

def factor (i : Digit) := if i=4 then 2 else 1

theorem localStep (i : Digit) :
    Sends (path i) gate (path i) (rep gate (factor i)) := by
  have a := (ring i).join (analyze i)
  unfold factor
  by_cases h : i=4
  · rw [if_pos h] at a ⊢; exact a
  · rw [if_neg h] at a ⊢; exact a

theorem bank (i : Digit) (n : Nat) :
    Sends (path i) (rep gate n) (path i) (rep gate (factor i*n)) := by
  rw [Action.rep.mul]
  exact Scale.copies (localStep i) n

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Doubler
