import Rule30.NorRecall

/-!
A two-address router on the one-site orbit. At each visit a
physical NOR supplies a selector. Zero toggles the left command,
one toggles the right. Both updated commands enter separate NOR
readers. The setup of the next visit is independent of all three
inputs, even when all three are changed on every visit.
-/
namespace Rule30.NorRouter
open Counter Pulse NorSweep BlockReturn Writeback Plan.Packed
open NorStream (toggle unchanged)
open NorStream.Section

set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

/-- At a visit the two command bits x and y lie seven sites apart.
The computed selector is three sites further right. -/
structure Input where
  x : Bool
  y : Bool
  sel : Bool

def Input.low (u : Input) := u.x ^^ (!u.sel)
def Input.high (u : Input) := u.y ^^ u.sel

def mode (i : Nat) := decide (i%2=1)
def span (b : Bool) := if b then 862 else 34
def origin (b : Bool) := if b then 1000 else 1588
def base (b : Bool) := if b then 2177 else 2143

/-- Time just before the selector is computed. -/
def before (i : Nat) := base (mode i)+896*(i/2)

def time (i : Nat) := before i + 1

def left (i : Nat) : Int := origin (mode i) - 2*(time i:Int)

theorem next_mode (i : Nat) : mode (i+1) = !mode i := by
  by_cases h : i%2=1
  · simp [mode,h,show ¬ (i+1)%2=1 by omega]
  simp [mode,h,show (i+1)%2=1 by omega]

theorem spacing (i : Nat) : before (i+1) = time i + (span (mode i)-1) := by
  unfold time before
  rw [next_mode]
  by_cases b : mode i = true
  · rw [b]
    simp only [span,base,Bool.not_true,if_true,Bool.false_eq_true,if_false]
    simp [mode] at b
    omega
  have m : mode i = false := Bool.eq_false_iff.mpr b
  rw [m]
  simp only [span,base,Bool.not_false,if_true,Bool.false_eq_true,if_false]
  simp [mode] at b
  omega

theorem span_pos (b : Bool) : 8 < span b := by cases b <;> decide

theorem next_time (i : Nat) : time (i+1) = time i + span (mode i) := by
  rw [time,spacing]
  have := span_pos (mode i)
  omega

theorem separated (i : Nat) : left (i+1)+10 < left i-1 := by
  unfold left
  rw [next_time,next_mode]
  cases mode i <;> simp [origin,span] <;> omega

theorem with_room (i : Nat) : left i+10 < 0 := by
  induction i with
  | zero => decide
  | succ i ih => have := separated i;omega

def ordinary (b : Bool) : Input := ⟨true,true,b⟩
abbrev Program := Nat → Input
def natural (i : Nat) := ordinary (mode i)

namespace Window

/-- Only the low 1607 bits of these words are used. -/
def entry (b : Bool) := orbit (base b)

def load (b : Bool) (u : Input) :=
  let j := origin b
  alter (alter (alter (next (entry b)) j (!u.x)) (j+7) (!u.y)) (j+10) (b ^^ u.sel)

def window (b : Bool) (u : Input) (k d : Nat) :=
  (evolve (load b u) k).testBit (origin b + 2*k + d)

theorem selector (b : Bool) :
    (entry b).testBit (origin b+8) = true ∧
    (entry b).testBit (origin b+9) = !b ∧
    (entry b).testBit (origin b+10) = false := by
  decide +revert +kernel

theorem fields (b : Bool) (u : Input) :
    window b u 0 0 = u.x ∧ window b u 0 7 = u.y ∧ window b u 0 10 = u.sel := by
  cases u
  decide +revert +kernel

theorem readers (b : Bool) (u : Input) :
    window b u 5 6 = true ∧ window b u 5 7 = u.high ∧ window b u 5 8 = false ∧
    (evolve (load b u) 7).testBit (origin b + 13) = true ∧
    window b u 7 0 = u.low ∧ window b u 7 1 = false := by
  cases u
  decide +revert +kernel

/-- The same two phases return, even after all eight diagnostic
settings at the present router. -/
theorem reset (b : Bool) (u : Input) :
    evolve (load b u) (span b-1) &&& ones 1607 = entry (!b) &&& ones 1607 := by
  cases u
  decide +revert +kernel

end Window
end Rule30.NorRouter
