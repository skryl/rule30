import Rule30.CopperLoomWitness
import Rule30.BobbinLaceWrite

/-! A spatial baseline for arbitrary Lace strings. Each operand is converted independently to a binary address. Space is exponential in the operand length. -/
namespace Rule30.Copper.Loom
open Rotor.Front.Pair.Compass hiding bit base clock after
open Queue.Flare
open Queue.Flare.Drift.Meet (station)
open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (base trace First double splice slide slideRun slideWord)
open Mill.Socket (bare clock Quiet Hit deadline)
open Packet (Has evolve)
open ForwardLoom.Bobbin.Fifo
open Center.Reverse (word)
set_option Elab.async false

open HiddenTile.Ivy.Fifo (Word)

/-- Low digit first, and a terminal one so that lengths are self-delimiting. -/
def address : Word → Nat
  | [] => 1
  | b::w => 2*address w+b.toNat

theorem nonzero (w : Word) : 0<address w := by
  induction w with
  | nil => decide
  | cons b w ih => rw [address];omega

theorem distinguish (a b : Word) : address a=address b ↔ a=b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => exact iff_of_true rfl rfl
    | cons b v =>
      have h := nonzero v
      exact iff_of_false (by rw [address,address];omega) (by intro c;cases c)
  | cons a u ih =>
    cases b with
    | nil =>
      have h := nonzero u
      exact iff_of_false (by rw [address,address];omega) (by intro c;cases c)
    | cons b v =>
      rw [address,address,List.cons.injEq,←ih]
      cases a <;> cases b <;> simp [Bool.toNat] <;> omega

def firstGate (u : Lace.Pairs) := station (address (u.map Prod.fst))
def secondGate (u : Lace.Pairs) := station (address (u.map Prod.snd))
def loom (u : Lace.Pairs) := line (firstGate u) (secondGate u)

theorem equalGate (u : Lace.Pairs) : firstGate u=secondGate u ↔ Lace.same u := by
  rw [firstGate,secondGate,Lace.same,←distinguish]
  unfold station;omega

theorem gates (u : Lace.Pairs) : 0<firstGate u ∧ 0<secondGate u := by
  unfold firstGate secondGate station;omega

variable {x : Row}

theorem laceSensed (u : Lace.Pairs)
    (h : ∀z<base (max (firstGate u) (secondGate u))+43,x z=loom u z) :
    (Lace.same u ↔ fires x) ∧
    (Lace.same u → Hit (trace x 2) (deadline (firstGate u))) ∧
    (¬Lace.same u → Quiet (trace x 2)) := by
  have p : inputs x (firstGate u) (secondGate u) := fun z l => h z (by unfold base at *;omega)
  have c := correct p (gates u).1 (gates u).2
  simpa only [equalGate,ne_eq] using c

theorem laceWired (u : Lace.Pairs)
    (h : ∀z<base (max (firstGate u) (secondGate u))+43,x z=loom u z) :
    Depth.stops (Lace.start u) ↔ fires x :=
  (Lace.equality u).trans (laceSensed u h).1

theorem lacePin (u : Lace.Pairs)
    (h : ∀z<base (max (firstGate u) (secondGate u))+43,x z=loom u z) :
    let k := min (firstGate u) (secondGate u)
    (run x 10 (contact k)=true ↔ Depth.stops (Lace.start u)) ∧
    ((∃t,double (column x k true) t) ↔ ¬Depth.stops (Lace.start u)) := by
  rw [laceWired u h]
  exact causal (fun z l => h z (by unfold base at *;omega) :
    inputs x (firstGate u) (secondGate u)) (gates u).1 (gates u).2

end Rule30.Copper.Loom
