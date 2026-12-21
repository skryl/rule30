import Rule30.ComplexityJoinMap
import Rule30.ComplexityRegular

/-! Pinning and timing for mixed lists of merge and permutation fields. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan

namespace Field.Pair.Prime
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 18000
set_option exponentiation.threshold 2048
namespace SelectMap
open Rule30.Complexity.Positive (Pin)
open Five (Digit Map)
variable {α : Type}
open Switch (zero load_append load_early load_late)

def Kind.block : Kind → Bool → List Tile
  | .perm => Finger.block
  | .low => JoinLow.block
  | .high => JoinHigh.block

def Kind.size : Kind → Nat
  | .perm => 9586
  | .low => 7350
  | .high => 11914

def Kind.charge : Kind → Nat
  | .perm => 565
  | .low => 433
  | .high => 702

def Kind.pin : Kind → Nat
  | .perm => 6555
  | .low => 4485
  | .high => 5913

theorem Kind.width (c : Kind) (b : Bool) : span (c.block b)=c.size := by
  cases c
  · exact Finger.span_block b
  · exact JoinLow.width b
  · exact JoinHigh.width b

theorem Kind.panel (c : Kind) (b : Bool) (i : Digit) :
    Trio.Panel (pattern i) (pattern (c.step b i)) (tape (c.block b)) c.size c.charge := by
  cases c
  · exact Finger.one b i
  · exact JoinLow.panel b i
  · exact JoinHigh.panel b i

theorem Kind.port (c : Kind) (b : Bool) (s : Tape) (i : Nat) (h : i<c.size) :
    Switch.load (c.block b) s i =
      if i=c.pin then b else Switch.load (c.block false) zero i := by
  cases c
  · exact Finger.pair b s i h
  · exact JoinLow.independent b s i h
  · exact JoinHigh.independent b s i h

def width : Script α → Nat
  | [] => 0
  | (c,_)::w => c.size+width w

def charge : Script α → Nat
  | [] => 0
  | (c,_)::w => c.charge+charge w

def layout (v : α → Bool) : Script α → List Tile
  | [] => []
  | (c,p)::w => c.block (Rule30.Complexity.Positive.load v p) ++ layout v w

theorem span_eq (v : α → Bool) (w : Script α) :
    span (layout v w)=width w := by
  induction w with
  | nil => rfl
  | cons a w ih => cases a; rw [layout,span_append,Kind.width,ih,width]

theorem panel (v : α → Bool) (w : Script α) (i : Digit) :
    Trio.Panel (pattern i) (pattern (execute v w i)) (tape (layout v w))
      (width w) (charge w) := by
  induction w generalizing i with
  | nil => exact Trio.Logic.idle _
  | cons a w ih =>
    obtain ⟨c,p⟩ := a
    let b := Rule30.Complexity.Positive.load v p
    have e := (c.panel b i).follow (ih _)
    have m : tape (layout v ((c,p)::w)) = fun s => tape (c.block b) (tape (layout v w) s) := by
      funext s
      exact tape_append _ _ _
    rw [m]
    exact e

def position : Script α → Nat → Pin α
  | [], _ => .z
  | (c,p)::w, j =>
    if j<c.size then if j=c.pin then p else
      Rule30.Complexity.Uniform.literal (Switch.load (c.block false) zero j)
    else position w (j-c.size)

theorem projected (v : α → Bool) (w : Script α) (j : Nat) :
    Rule30.Complexity.Positive.load v (position w j)=Switch.load (layout v w) zero j := by
  induction w generalizing j with
  | nil => rfl
  | cons a w ih =>
    obtain ⟨c,p⟩ := a
    rw [position,layout,load_append]
    split
    next h =>
      rw [c.port (Rule30.Complexity.Positive.load v p) (Switch.load (layout v w) zero) j h]
      split
      · rfl
      · exact Rule30.Complexity.Uniform.value _ _
    next h =>
      rw [load_late _ _ _ (by rw [Kind.width];omega),Kind.width,ih]

end SelectMap
end Field.Pair.Prime
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
