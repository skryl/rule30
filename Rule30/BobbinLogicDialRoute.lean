import Rule30.BobbinLogicDialMark

/-! A steering word emits the same three on both sides of the unique
marker. The steering positions select an arbitrary digit in one sweep. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Reel.Dial
open Drift (Sends flat)
open Action (rep)
set_option Elab.async false

/-- The incoming path changes only at the marked position. -/
def path8 : Bool → Tape
  | false => [1,3,1,4,0,0,1,1]
  | true => [0,3,3,1,2,3,0,3]

def steering : Tape := [0,0,4,4,0,4,0,2,1,2,1,1,1,0,2,2,1,1,1,4,1,1,0,0,0,1,1,1,2,1,1,0,0,4,0,2,1]

theorem mark_ok : Sends (path8 false) marked (path8 true) [0] := by
  apply sound
  decide +kernel

theorem steering_ok (seen : Bool) (k : Nat) :
    Sends (path8 seen) (rep steering k) (path8 seen) (ticks 3 k) := by
  have h : Sends (path8 seen) steering (path8 seen) [3] := by
    apply sound
    cases seen <;> decide +kernel
  exact Scale.copies h k

def pin (a r : Digit) :=
  enclose route route (rep steering r.val) (rep steering (5-r.val)) (test a)

def scanPath (seen : Bool) := flat 22 ++ path8 seen ++ [0]
def present (b : Bool) (r : Digit) : Tape := if b then [r] else []

theorem last_ok (on : Bool) (r : Digit) :
    Sends [0] (ticks 3 r.val ++ present on 0 ++ ticks 3 (5-r.val)) [0] (present on r) := by
  apply sound
  decide +revert +kernel

theorem hit_ok (N : Nat) (r : Digit) :
    Sends (scanPath false) (material N (pin (phase N) r)) (scanPath true) [r] := by
  have a := test_ok N (phase N)
  rw [signal,if_pos rfl] at a
  have b := ((steering_ok false r.val).join mark_ok).join (steering_ok true (5-r.val))
  exact ((enclose_ok (d:=22) rfl a _ _).thenRun b).thenRun (last_ok true r)

theorem miss_ok (N : Nat) (a r : Digit) (seen : Bool) (h : phase N ≠ a) :
    Sends (scanPath seen) (material N (pin a r)) (scanPath seen) [] := by
  have f := test_ok N a
  rw [signal,if_neg h] at f
  have b := ((steering_ok seen r.val).join (Sends.empty _)).join (steering_ok seen (5-r.val))
  exact ((enclose_ok (d:=22) rfl f _ _).thenRun b).thenRun (last_ok false r)

end Rule30.ForwardLoom.Bobbin.Fifo.Reel.Dial
