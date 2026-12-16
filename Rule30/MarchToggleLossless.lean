import Rule30.MarchToggleFinite

namespace Rule30.MovingReel.March.Toggle
open Drive (Command)
open Cache (keep)
open Echo (Segment Has Runs West route field Agree)
open Duo (live)
open Center.Reverse (word)
open ForwardLoom.Braid (view view_run)
set_option maxRecDepth 10000
set_option maxHeartbeats 5600000
set_option Elab.async false

variable {p q z : Row} {a b c d : Bool} {n i : Nat}

/-! With a gate that is permutive in its first argument, neither
independent input can be lost between rounds. -/
open Fifo (Gate lane)

def decode (f : Gate) (u : Bool × Bool) :=
  let c := !u.1
  let b := u.2 ^^ c
  (f true b == c,b)

def reversible (p : Plan) := ∀n b,(p n).op false b≠(p n).op true b

theorem inverse (f : Gate) (h : ∀b,f false b≠f true b) (a b : Bool) :
    decode f (!(f a b),b ^^ f a b)=(a,b) := by
  have e := h b
  cases a <;> cases l : f false b <;> cases r : f true b <;>
    cases b <;> simp_all [decode]

theorem preserve (p : Plan) (h : reversible p) (a b c d : Bool) (n : Nat)
    (g : value p a b n=value p c d n) : (a,b)=(c,d) := by
  induction n with
  | zero => exact g
  | succ n ih =>
    apply ih
    have e := congrArg (decode (p n).op) g
    rw [value,value,inverse (p n).op (h n),inverse (p n).op (h n)] at e
    exact e

theorem separate (p : Plan) (h : reversible p) (a b c d : Bool) (n : Nat)
    (g : ∀i : Nat,1≤i → i≤2 →
      lane (frame (boot p a b) p n) i=lane (frame (boot p c d) p n) i) :
    (a,b)=(c,d) := by
  apply preserve p h a b c d n
  have s := reads p a b n
  have t := reads p c d n
  exact Prod.ext (s.1.symm.trans ((g 1 (by decide) (by decide)).trans t.1))
    (s.2.symm.trans ((g 2 (by decide) (by decide)).trans t.2))

end Rule30.MovingReel.March.Toggle
