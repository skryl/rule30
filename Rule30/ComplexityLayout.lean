import Rule30.ComplexityTrigger

/-!
Wiring condition for the one-label lookup. The tile at a given time
may depend on that time. The remaining stock has to receive a fixed
number of clock pulses. No variable of the program enters this condition.
-/
namespace Rule30.Complexity.Sweep
set_option maxHeartbeats 400000
set_option maxRecDepth 7500
set_option Elab.async false

variable {α : Type} {n : Nat}
open RingScan
open ForwardLoom.Bobbin.Relay Shadow.Control
open Rail.Profile.Fifteen.Branch.Pick.Short.Twin Stage
open Rail.Profile.TwentyThree.ArrayBit.Parallel Field Pair.Trio.Logic Store
variable {x s : Tape} {i j : Nat}
namespace Trigger

variable {g : Trigger n} {budget : Nat}

def before (n : Nat) (pulses : Nat → Nat) : Nat → Tape → Tape
  | 0,s => s
  | t+1,s => reserve (pulses t) (Flow.back (2*n+2) s)

structure Layout (g : Trigger n) (budget : Nat) where
  tile : Nat → Tape → Tape
  pulses : Nat → Nat
  fixed : ∀ t, t<budget → Prefix (tile t) g.width
  align : ∀ t, t<budget → ∀ s,
    before n pulses t (g.pack s)=tile t (reserve (pulses t) s)

variable (g : Trigger n)

def port : List (Slot α n) → Nat → Nat → Option (Option α)
  | [],_,_ => none
  | a::p,k,z =>
    match Flow.keyAt (code a) (k+g.width) z with
    | some key => some key
    | none => port p (k+g.span) z

variable {g : Trigger n}

private theorem move (u : α → Bool) (p : Flow.Program α) (s : Tape) (k : Nat) :
    reserve k (Flow.string u p s)=Flow.string u p (reserve k s) := by
  induction p with
  | nil => rfl
  | cons a p ih => rw [Flow.string,Flow.string,Flow.Op.moveReserve,ih]

private theorem widen (u : α → Bool) (p : Flow.Program α) :
    Prefix (Flow.string u p) (5308*p.length) := by
  induction p with
  | nil => exact fixed (fun _ => false) 0
  | cons a p ih =>
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm]
    exact (a.op.size _).thenDo ih

namespace Layout
variable (l : Layout g budget) (v v' : α → Bool)

theorem peel (a : Slot α n) (p : List (Slot α n)) (s : Tape) (t : Nat) (b : t<budget) :
    before n l.pulses t (g.plan v (a::p) s)=
      l.tile t (Flow.string (input v) (code a) (before n l.pulses (t+1) (g.plan v p s))) := by
  change before n l.pulses t (g.pack (Flow.load (input v) (code a) (g.plan v p s)))=_
  rw [l.align t b,Flow.flattenLoad,total,move,before]

theorem every (p : List (Slot α n)) (t : Nat) (b : t+p.length≤budget)
    (s : Tape) (z : Nat) {w : Tape → Tape} (h : Prefix w j) :
    steps (w (before n l.pulses t (g.plan v p s))) 2 z=
      match g.port p j z with
      | some key => input v key
      | none => steps (w (before n l.pulses t (g.plan v' p s))) 2 z := by
  induction p generalizing t w j with
  | nil => simp only [plan,List.foldr_nil,port]
  | cons a p ih =>
    rw [List.length_cons] at b
    have m : t<budget := by omega
    rw [l.peel v a p s t m,l.peel v' a p s t m,port]
    have q := h.thenDo (l.fixed t m)
    have r := Flow.bits (input v) (input v') (code a)
      (before n l.pulses (t+1) (g.plan v p s)) q z
    cases k : Flow.keyAt (code a) (j+g.width) z with
    | some key =>
      rw [k] at r
      exact r
    | none =>
      rw [k] at r
      have e := q.thenDo (widen (input v') (code a))
      rw [total,Nat.add_assoc j] at e
      exact r.trans (ih (t+1) (by omega) e)

end Layout
end Trigger
end Rule30.Complexity.Sweep
