import Rule30.TwinRelayCore

/-!
The 25-bit word returns its three incoming scan states unchanged,
including the data bit. Its third output synchronizes the next three
scans regardless of their earlier history.
-/
namespace Rule30.Twin.Loop
open RingScan RingScan.Carry

def key : Nat → Bool
  | 0 | 2 | 4 | 5 | 6 | 8 | 10 | 14 | 18 | 22 => true
  | _ => false

def label (v : Bool) : Nat → Bool
  | 0 | 4 | 6 | 7 | 8 | 13 | 15 | 16 | 21 | 23 | 24 => v
  | 1 | 3 | 9 | 11 | 12 | 17 | 19 | 20 => !v
  | _ => false

def bridge : Triple := ⟨cold,cold,hot⟩

def command (v : Bool) : Nat → Bool
  | 0 => !v
  | 1 => true
  | _ => false

def hand : Nat → Bool
  | 2 | 3 => true
  | _ => false

def walks (q : Triple) (f : Tape) : Nat → Triple
  | 0 => q
  | i+1 => joint (walks q f i) (f i)

theorem initial : walks empty (fun i => decide (i=0 ∨ i=3 ∨ i=4)) 5=bridge := by decide

theorem route (v : Bool) : walks bridge (command v) 4=ready v := by cases v <;> decide

theorem change (v : Bool) : walks (ready v) hand 4=done := by cases v <;> decide

theorem branch (v : Bool) (i : Nat) (a : i<4) :
    (walks (ready v) hand (i+1)).z.bit=command v i := by
  match i with
  | 0 | 1 | 2 | 3 => cases v <;> decide
  | _+4 => omega

theorem base (v : Bool) : walks (ready v) key 25=ready v := by
  cases v <;> decide

theorem emits (v : Bool) (i : Nat) (a : i<25) :
    (walks (ready v) key (i+1)).z.bit=label v i := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 =>
    cases v <;> decide
  | _+25 => omega

end Rule30.Twin.Loop
