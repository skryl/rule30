import Rule30.QueueVetoTraceCycle

/-! An eastern part of a diagnostic can be analyzed on the reference
chain. All interventions commute with translation and eastern cut. -/
namespace Rule30.QueueVeto.Frontier.Trace
open Rotor.Front.Pair.Compass hiding bit
open Queue.Tower.Sentry.Canal hiding first
open Queue.Fast (Clock Top)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body parse State Move)
open Ruler (frame)
open Pulse (Word)
open Copper.Pad (program first second)
open CyclicScan
open Parity (bit odd total)
open Repetition
open Duet (change repeatAt)

def East (x y : Row) (d r : Int) := ∀ i≥r, x (d+i)=y i

variable {x y : Row} {d r : Int}

theorem East.run (e : East x y d r) (t : Nat) :
    East (Rule30.run x t) (Rule30.run y t) d (r+↑t) := by
  intro i l
  rw [←Copper.translate]
  exact light_cone (fun k h _ => e k (by omega))

theorem East.toggle (e : East x y d r) (j : Int) (a : Bool) :
    East (change x (d+j) a) (change y j a) d r := by
  intro i l
  by_cases h : i=j
  · rw [h,change.bit,change.bit,e _ (by omega)]
  rw [change.other _ _ _ (by omega),change.other _ _ _ h,e _ l]

theorem East.pair (e : East x y d r) (j : Int) (a b : Bool) :
    East (repeatAt x (d+j) a b) (repeatAt y j a b) d (r+9) := by
  have z := (((e.run 2).toggle j a).run 7).toggle j b
  rwa [show r+↑(2:Nat)+↑(7:Nat)=r+9 by omega] at z

theorem East.chain (e : East x y d r) (j : Int) (u : Edits) (t : Nat) :
    East (cycle x (d+j) u t) (cycle y j u t) d (r+↑t) := by
  induction u generalizing x y r j t with
  | nil => exact e.run _
  | cons p u ih =>
    rcases p with ⟨a,b⟩
    rw [cycle,cycle,show d+j-7=d+(j-7) by omega]
    split
    · exact e.run _
    split
    · have z := ((e.run 2).toggle (j-7) a).run (t-2)
      rwa [show r+↑(2:Nat)+↑(t-2)=r+↑t by omega] at z
    have z := ih (e.pair (j-7) a b) (j-7) (t-9)
    rwa [show r+9+↑(t-9)=r+↑t by omega] at z

end Rule30.QueueVeto.Frontier.Trace
