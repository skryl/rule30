import Rule30.CopperFugueAuthentic

/-! The genuine compiled tape is long enough for the shared pin to precede the terminal launch. Both consecutive zeros forming the first alarm occur strictly during that exact phase-zero write. -/
namespace Rule30.Copper.Fugue
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass hiding clock base
open Queue.Binary (age body parse elapsed Move)
open Queue.Fast (Clock shape)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Dial
open Queue.Flare
open Mill (base trace double)
open Mill.Socket (Hit Quiet deadline)
open Queue.Flare.Drift.Meet (station)
open Pulse (Word)
open Ruler (frame)
open Track.Latch (initial seed table Emitter)
open GuardFork (Socket)
open Track (Lane Sym)
open Track.Mirror (X Y Letter extra)
open Track.Latch.Script (alphabet controller)
open Loom (address fires)
open Track (Triple High)

set_option Elab.async false
set_option maxRecDepth 6200

theorem large {α : Type} (a : Track.Alphabet α) (c : Track.Controller α) (w : List α) :
    256≤(Weave.input (Track.Latch.input a c w)).length := by
  have f : 2*(8*(Track.Latch.enlarge a).B)≤(Track.Latch.input a c w).length :=
    Track.Latch.framed_length a c [] _ .even
  have h := (Track.Latch.enlarge a).base
  rw [Weave.length]
  omega

variable {P v : Word} {x : Ticket} {H : Prop}

theorem deep (a : accepted P (Weave.input v) x) (h : 256≤(Weave.input v).length) :
    248≤rank x := by
  have := length_bound a
  omega

variable (e : Emitter P v H)
include e

theorem firstPrice (a : accepted P (Weave.input v) x) :
    Seal.period (table P) (Weave.input v)*age 0 (Weave.input v)+
      (install P (Weave.input v) x).visit (rank x)=517*unit P (Weave.input v) x := by
  refine atTime _ _ _ (real e _) ?_
  change age (rank x) (iterateSource CTS.next (initial P v) (rank x)).tape=_
  rw [((exactAlarm e x).mp ((decision _ _ _).mpr a)).2]
  exact Aria.weight _

theorem secondPrice (a : accepted P (Weave.input v) x) :
    Seal.period (table P) (Weave.input v)*age 0 (Weave.input v)+
      (install P (Weave.input v) x).visit (rank x+1)=2099206*unit P (Weave.input v) x := by
  refine atTime _ _ _ (real e _) ?_
  change age (rank x+1) (iterateSource CTS.next (initial P v) (rank x+1)).tape=_
  rw [Code.plus,((exactAlarm e x).mp ((decision _ _ _).mpr a)).2]
  exact Piano.price _

theorem during (a : accepted P (Weave.input v) x) (l : 0<x.length) :
    let u := Weave.input v
    let q := install P u x
    moment P u x+10<q.visit (rank x) ∧
    q.visit (rank x)+1<deadlineAt P u x ∧ deadlineAt P u x<q.visit (rank x+1) := by
  have g := budget P _ _ (growing e a l)
  have d := range P (Weave.input v) x
  have f := firstPrice e a
  have b := secondPrice e a
  have r : 0<unit P (Weave.input v) x := Nat.lt_of_lt_of_le (Nat.two_pow_pos _) (power _ _ _)
  dsimp only
  unfold moment
  omega

end Rule30.Copper.Fugue
