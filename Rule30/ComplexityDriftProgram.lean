import Rule30.ComplexityDriftShift

/-!
A schedule assigns a count code to each program position. Both the
numeric code and the instructions are fixed before any input is known.
The largest counter value of the logical scan is 2n−2.
-/
namespace Rule30.Complexity.Sweep.Drift
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000
set_option Elab.async false

variable {α : Type} {n δ : Nat} {f : Nat → Nat}
open RingScan
open ForwardLoom.Bobbin.Relay Shadow.Control
open Rail.Profile.Fifteen.Branch.Pick.Short.Twin Stage
open Rail.Profile.TwentyThree.ArrayBit.Parallel Field Pair.Trio.Logic Store

def slots (n : Nat) := 2*n-1

theorem stays (v : α → Bool) (a : Slot α n) (i : Nat) (hi : i<slots n) :
    count v a i<slots n := by
  have := (target v a.toBranch).isLt
  have := a.after.isLt
  unfold count slots
  unfold slots at hi
  split <;> omega

structure Schedule (α : Type) (n : Nat) where
  length : Nat
  p : Nat → Nat → Nat
  out : Nat → Nat → Nat
  zero : ∀t,p t 0=0
  test : ∀t i,i<slots n → (p t i=0 ↔ i=0)
  issue : Nat → Slot α n → Flow.Program (Option α)
  size : ∀t a,(issue t a).length=length
  key : ∀t a,((issue t a).map Flow.Inst.key).filterMap id=[a.key]
  moves : ∀t (a : Slot α n) (v : α → Bool) i, i<slots n →
    let q := Flow.State.mk (out t i) (decide (p t i=0))
    Flow.legal (input v) (issue t a) q ∧
    Flow.result (input v) (issue t a) q=⟨p (t+1) (count v a i),false⟩

def sequence (b : Bounded n δ f) : Nat → Code n δ
  | 0 => initial n δ
  | t+1 => (sequence b t).next b

def schedule (α : Type) (b : Bounded n δ f) : Schedule α n where
  length := 2*cap n δ f+1
  p t := (sequence b t).p
  out t i := f ((sequence b t).p i)
  zero t := (sequence b t).zero
  test t i h := (sequence b t).test i (by unfold slots at h;omega)
  issue t := (sequence b t).actions b
  size t a := (sequence b t).size b a
  key t a := (sequence b t).key b a
  moves := by
    intro t a v i h
    exact (sequence b t).correct b v a i (by unfold slots at h;omega)

/-- A stationary sparse code can avoid testing most count values. -/
structure Chain (n : Nat) where
  p : Nat → Nat
  shift : Nat
  first : Nat
  bound : Nat
  zero : p 0=0
  test : ∀i,i<slots n → (p i=0 ↔ i=0)
  positive : 0<shift
  start : first≤shift
  upper : ∀i,i<slots n → p i+shift≤bound

namespace Chain
variable (c : Chain n)

def jump (a : Slot α n) (i : Fin n) : Fin (c.bound+1) :=
  ⟨c.p (a.after.val+i.val) + c.shift - c.first,by
    have := a.after.isLt
    have := i.isLt
    have := c.upper (a.after.val+i.val) (by unfold slots;omega)
    omega⟩

def branch (a : Slot α n) : Branch α (c.bound+1) :=
  ⟨a.key,c.jump a a.low,c.jump a a.high⟩

def out : Nat → Nat
  | 0 => c.first
  | i+1 => c.p i + c.shift

def scan (α : Type) : Schedule α n where
  length := 2*c.bound+1
  p _ := c.p
  out _ := c.out
  zero _ := c.zero
  test _ := c.test
  issue _ a := Trim.code (c.branch a) c.shift
  size _ a := Trim.total _ _ (by
    have := a.low.isLt
    have := c.upper 0 (by unfold slots;omega)
    omega)
  key _ a := Trim.key (c.branch a) _
  moves := by
    intro t a v i h
    dsimp only
    apply Trim.correct v _ _ _ _ _ c.positive
    simp only [decide_eq_true_eq,c.test i h]
    cases i with
    | zero =>
      have := c.start
      cases e : v a.key <;> simp [out,target,branch,jump,count,e] <;> omega
    | succ i => simp [out,count]

end Chain

end Rule30.Complexity.Sweep.Drift
