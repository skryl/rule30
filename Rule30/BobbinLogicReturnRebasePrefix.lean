import Rule30.BobbinLogicReturnRebaseScale
import Rule30.BobbinLogicTailResonanceOrder

/-! The first five copies of the quotient unit immediately acquire
an incompatible leading block under constant phase 0, 1, 2 or 4.
These short prefixes are closed under further sweeps at the same
phase, so no later bounded choice of a return time repairs them. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Rebase.Fixed
open Action (rep act below)
open Calls.Tail.Resonance (invisible)
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8000

def bulk (q : Digit) := (send q (rep unit 5)).ones
def pattern (q : Digit) (b : Bool) : Tape :=
  match q.val,b with
  | 0,false => [2,2,2,2,2,1,1,1,1,1,2]
  | 0,true => [1,1,1,1,1,2,2,2,2,2,1]
  | 1,false => [2,2,2,2,2,3,4]
  | 1,true => [2,2,2,2,2,4,0]
  | 4,true => [1]
  | _,_ => [4]

def advance (q : Digit) (b : Bool) := if q=4 then true else (!b)

theorem entered (q : Digit) (h : q≠3) :
    pattern q false <+: (send q (bulk q)).ones := by
  decide +revert +kernel

theorem closed (q : Digit) (b : Bool) (h : q≠3) :
    pattern q (advance q b) <+: (send q (pattern q b)).ones := by
  decide +revert +kernel

theorem outside (q : Digit) (b : Bool) (h : q≠3) :
    (pattern q b).length≤(bulk q).length ∧ ¬pattern q b <+: bulk q := by
  decide +revert +kernel

theorem carried (q : Digit) {u v : Tape} (h : u <+: v) :
    (send q u).ones <+: (send q v).ones := by
  obtain ⟨w,rfl⟩ := h
  rw [send.append]
  exact List.prefix_append _ _

def clock (q : Digit) (h : Nat) := List.replicate h q

theorem persist (q : Digit) (e : q≠3) (h : Nat) :
    ∃b, pattern q b <+: below (bulk q) (clock q (h+1)) := by
  induction h with
  | zero => exact ⟨false,entered q e⟩
  | succ h ih =>
    obtain ⟨b,d⟩ := ih
    refine ⟨advance q b,?_⟩
    rw [clock,List.replicate_succ',Action.below.append]
    exact (closed _ _ e).trans (carried _ d)

theorem incompatible (q : Digit) (e : q≠3) (h : Nat) (u v : Tape) :
    below (bulk q) (clock q (h+1)) ++ u ≠ bulk q ++ v := by
  intro a
  obtain ⟨b,g⟩ := persist q e h
  obtain ⟨l,x⟩ := outside q b e
  have j := g.trans (List.prefix_append _ u)
  rw [a] at j
  obtain ⟨w,z⟩ := j
  have y := congrArg (List.take (pattern q b).length) z
  rw [List.take_left,List.take_append_of_le_length l] at y
  apply x
  rw [y]
  exact List.take_prefix _ _

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Rebase.Fixed
