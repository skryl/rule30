import Rule30.CopperLoomLace

/-! All equal-width Lace operands, arbitrary bit strings. A late decision contact has a single-site causal veto and its ordinary value agrees with source exhaustion at that command count. -/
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

open Queue.Flare.Drift.Meet (pointValue after trial endTime)
open ForwardLoom.Bobbin (source)
open HiddenTile.Ivy.Fifo (Word)

theorem bounds (w : Word) :
    2^w.length≤address w ∧ address w<2^(w.length+1) ∧ w.length<address w := by
  induction w with
  | nil => decide
  | cons b w ih =>
    rw [List.length_cons,Nat.pow_succ,show w.length+1+1=w.length+2 by omega,
      Nat.pow_add,address]
    rw [Nat.pow_succ] at ih
    have g : b.toNat≤1 := by cases b <;> decide
    omega

def location (u : Lace.Pairs) := min (address (u.map Prod.fst)) (address (u.map Prod.snd))

theorem cost (u : Lace.Pairs) :
    2^u.length≤location u ∧ location u<2^(u.length+1) ∧ u.length<location u := by
  have h := bounds (u.map Prod.fst)
  have g := bounds (u.map Prod.snd)
  rw [List.length_map] at h g
  unfold location;omega

theorem dated (u : Lace.Pairs) :
    HiddenTile.Ivy.Fifo.line source (Lace.start u) (trial (location u))=[] ↔ Lace.same u := by
  rw [Lace.haltedAt]
  refine ⟨And.left,fun h => ⟨h,?_⟩⟩
  rw [Lace.predicted u h]
  have g := List.count_le_length (l:=u.map Prod.fst) (a:=true)
  rw [List.length_map] at g
  have f := (cost u).2.2
  unfold trial;omega

variable {x : Row}

theorem mobile (u : Lace.Pairs)
    (h : ∀z<base (max (firstGate u) (secondGate u))+43,x z=loom u z) :
    let p := location u
    (Lace.same u → Lyre.record x 0 p=150 ∧ pointValue x 0 p=true ∧ Quiet (after x 0 p)) ∧
    (¬ Lace.same u → Lyre.record x 0 p=124 ∧ pointValue x 0 p=false ∧
      Hit (after x 0 p) (endTime p)) := by
  have t := prepare (fun z l => h z (by unfold base at *;omega) :
    inputs x (firstGate u) (secondGate u))
  rw [show min (firstGate u) (secondGate u)=station (location u) by
      unfold firstGate secondGate location station;omega] at t
  have l := (cost u).2.2
  constructor
  · intro g
    have a := (equalGate u).mpr g
    rw [decide_eq_true (by omega : firstGate u≤secondGate u),
        decide_eq_true (by omega : secondGate u≤firstGate u)] at t
    exact respond t (by omega) (by omega)
  intro g
  have a : firstGate u≠secondGate u := fun e => g ((equalGate u).mp e)
  exact withhold t (by simp;omega) (by simp;omega) (by omega) (by omega)

end Rule30.Copper.Loom
