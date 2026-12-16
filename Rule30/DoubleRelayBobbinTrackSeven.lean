import Rule30.TrackChimeTrioSlot

/-! The seven-phase listener reuses the physical Trio tables. At the
selected phase a high advances one place, at other phases it resets.
Checkpoint 3 is permanent. A bypass can see an arbitrary bit. -/
namespace Rule30.TrackChime.Seven
open Beat (Kind Pin)
open Trio (State touch encode)
set_option Elab.async false

def date (n : Nat) := 4194304*n
def active (n : Nat) : Bool := decide (date n%7=5)

def pin (p : Bool) (j : Nat) : Pin :=
  if j%4=0 then 2 else if j%4=1 then 1 else if p ∧ j%4=2 then 0 else 3

def driver (p : Bool) (j : Nat) : Kind :=
  if !p || j%4==3 then 0 else if j%4=1 then 3 else 1

def high (p : Bool) (s : State) : State :=
  if s=3 then 3 else if p then (if s=2 then 3 else if s=1 then 2 else 1) else 0

def latch (p : Bool) (s : State) (b : Bool) := if b then high p s else s

def turn (p : Bool) (j : Nat) (s : State) (b : Bool) :=
  touch (driver p j) (pin p j) s b

def choose (s : State) (a b c : Bool) : Bool :=
  if s=2 then a else if s=1 then b else c

theorem cycle (p : Bool) (s : State) (a b c d : Bool) :
    turn p 3 (turn p 2 (turn p 1 (turn p 0 s a) b) c) d =
      latch p s (choose s a b c) := by decide +revert +kernel

def ask (p : Bool) (j : Nat) (s : State) := encode (pin p j) s=5

/-- On any run, the port requests a value at most once in a block.
This characterization even allows unrelated bits in the bypass slots. -/
theorem unique (p : Bool) (s : State) (a b c : Bool) :
    (ask p 0 s ↔ s=2) ∧
    (ask p 1 (turn p 0 s a) ↔ s=1) ∧
    (ask p 2 (turn p 1 (turn p 0 s a) b) ↔ p=true ∧ s=0) ∧
    ¬ask p 3 (turn p 2 (turn p 1 (turn p 0 s a) b) c) := by
  unfold ask
  decide +revert +kernel

end Rule30.TrackChime.Seven
