import Rule30.BobbinLogicTailResonanceQuotientCycle

/-! Equalize every multiply and erase instruction to 87 sweeps. The raw
number of commands in a sweep is still data dependent. The successor
unit need only agree on one sweep. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Resonance.Quotient.Clock
open Action (rep)
open Drift (Sends convert realizes)
set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 1400000

abbrev Coefficient := Option (Fin 6)
def factor : Coefficient → Nat
  | none => 0
  | some m => Rebase.scalar m
def path : Coefficient → Tape
  | none => Trio.Branch.dropAll
  | some m => Rebase.history m
def image : Coefficient → Tape
  | none => []
  | some m => Rebase.image m
def pad (b : Bool) (m : Coefficient) := 87-duration b-(path m).length
def route (b : Bool) (m : Coefficient) := idle (pad b m)++path m
def make (b : Bool) (m : Coefficient) (x : Tape) :=
  convert (terminal b::(route b m).dropLast) (route b m) x

theorem time (b : Bool) (m : Coefficient) :
    duration b+(route b m).length=87 := by
  cases m <;> decide +revert +kernel

theorem ends (b : Bool) (m : Coefficient) :
    (route b m).dropLast++[0]=route b m := by
  cases m <;> decide +revert +kernel

theorem feed (b : Bool) (m : Coefficient) :
    Sends (route b m) [2] (route b m) (image m) := by
  have g : Sends (path m) [2] (path m) (image m) := by
    cases m with
    | none => exact Trio.Branch.erase
    | some m => exact Rebase.grow m
  exact (fixed (pad b m)).thenRun g

theorem equal (m : Coefficient) (n : Nat) (p : Digit) :
    send p (rep (image m) n)=send p (rep unit (factor m*n)) := by
  cases m with
  | some m => exact Rebase.many m n p
  | none =>
    have h : rep [] n=[] := by
      induction n with
      | zero => rfl
      | succ n ih => rw [rep,ih];rfl
    rw [image,factor,Nat.zero_mul,h];rfl

theorem drive (b : Bool) (m : Coefficient) (x : Tape) (n : Nat) :
    turns ⟨terminal b,make b m x++Memory.data n⟩ (route b m).length =
      ⟨0,x++rep (image m) n⟩ := by
  have l : (terminal b::(route b m).dropLast).length=(route b m).length := by
    have h := congrArg List.length (ends b m)
    simpa only [List.length_append,List.length_singleton,List.length_cons] using h
  have a := (realizes _ _ x l).join (Fifo.Scale.copies (feed b m) n)
  have k := Fifo.Scale.closes (p:=terminal b) (q:=0)
    (i:=terminal b::(route b m).dropLast) (a:=make b m x++Memory.data n)
    (by rw [show Action.act (make b m x++Memory.data n) _=_ from a.1]
        rw [List.cons_append,ends])
  rw [l] at k
  exact k.trans (congrArg (State.mk 0) a.2)

theorem burn (n : Nat) (b : Bool) (p : Digit) (g : Bool → Tape)
    (m : Coefficient) (x : Tape) (h : g b=make b m x) :
    turns (entry p (site p g) (count n b)) 87 = ⟨0,x++rep (image m) n⟩ := by
  rw [←time b m,turns.add,start,h,drive]

theorem shifted (x : State) (r : Nat) :
    turns (turn x) r=turn (turns x r) := by
  change turns (turns x 1) r=turns x (r+1)
  rw [←turns.add,Nat.add_comm]

def next (t : Tape) (d : Nat) := t++rep unit d

theorem result (n : Nat) (b : Bool) (p : Digit) (g : Bool → Tape)
    (m : Coefficient) (d : Nat) (t : Tape) (h : g b=make b m (next t d)) :
    turns (turn (entry p (site p g) (count n b))) 87 =
      turn (entry 0 t (d+factor m*n)) := by
  rw [shifted,burn n b p g m (next t d) h]
  change send 0 ((_++_)++rep (image m) n)=send 0 (t++rep unit (d+factor m*n))
  rw [rep.add,←List.append_assoc,send.append,equal,send.append 0 (t++rep unit d)]

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Resonance.Quotient.Clock
