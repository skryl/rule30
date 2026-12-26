import Rule30.BobbinLogicReturnCyclerTwinProductDigit

/-! Transfer an arbitrary untouched binary field through a live Trio
arithmetic call on residues three and one. The two ports are fixed
independently of the field. They are consumed on this call. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Trio.Hold
open Action (rep)
open Drift (Sends convert realizes)
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

def leftLink : Tape := [2,0,1,4,0,1,1,1,1,2,1,3,3,1,0,0,3,1,1,1,0,1,1,1,4,0,2,2,0,3,3,1,0,0,0,0,2,2,0,0,1,1,1,1]
def rightLink : Tape := [1,0,0,1,1,1,0,0,4,0,1,0,1,1,0,0,1,2,2,2,0,0,2,1,1,0,0,0,0,2,2,2,2]

def history (i : Site) : Tape :=
  if i = 0 then [0,0,1,0,4,0,0] else [1,0,4,0,0,0,0]

def code (b : Bool) : Digit := if b then 2 else 0

theorem connect (i : Site) (h : i ≠ 2) :
    Sends (pulse i) leftLink (history i) [] ∧
    Sends (history i) rightLink (pulse i) [] := by
  have a : i=0 ∨ i=1 := (show ∀x : Site, x≠2 → x=0 ∨ x=1 by decide) i h
  rcases a with rfl|rfl <;> constructor <;> apply Reel.sound <;> decide +kernel

def rest (k : Nat) := [0] ++ rep [0,0] k

theorem bank (i : Site) (k : Nat) (w : List Bool) :
    Sends (history i ++ rest k) (w.map code) (history i ++ rest k) (w.map code) := by
  induction w with
  | nil => exact Sends.empty _
  | cons b w ih =>
    have a : Sends (history i ++ [0]) [code b] (history i ++ [0]) [code b] := by
      clear ih
      apply Reel.sound
      decide +revert +kernel
    have c : Sends [0,0] [code b] [0,0] [code b] := by
      clear ih a
      apply Reel.sound
      decide +revert +kernel
    have u : Sends (rep [0,0] k) [code b] (rep [0,0] k) [code b] := by
      clear ih a
      induction k with
      | zero => exact ⟨rfl,rfl⟩
      | succ k j => exact c.thenRun j
    have t := a.thenRun u
    rw [List.append_assoc] at t
    exact t.join ih

def field (w : List Bool) := leftLink ++ w.map code ++ rightLink

theorem stay (i : Site) (h : i ≠ 2) (k : Nat) (w : List Bool) :
    Sends (pulse i ++ rest k) (field w) (pulse i ++ rest k) (w.map code) := by
  obtain ⟨a,b⟩ := connect i h
  have g := ((a.thenRun (Sends.empty (rest k))).join (bank i k w)).join
    (b.thenRun (Sends.empty (rest k)))
  rw [List.nil_append,List.append_nil] at g
  exact g


theorem size (w : List Bool) : (field w).length = 77 + w.length := by
  rw [field,List.length_append,List.length_append,List.length_map,
    show leftLink.length=44 from rfl,show rightLink.length=33 from rfl]
  omega

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Trio.Hold
