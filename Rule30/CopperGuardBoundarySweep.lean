import Rule30.CopperGuardBoundarySlot

/-!
After q complete records of the second generation, the queue is
the unread suffix followed by exactly the selected letters from
the first q records. The latter constitute a real third generation.
-/
namespace Rule30.Copper.GuardBoundary
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Queue.Fast (Clock raw)
open Queue.Binary (age body)
open Queue.Flare (Base gate terminal Socket same inspect)
open Queue.Flare.Mill (slide slideRun)
open CTS (Program)
open Ruler (frame)
set_option maxRecDepth 8192
set_option Elab.async false
open Queue.Flare.Focus.Path (state live)
open Queue.Binary (elapsed Loaded Move parse)
open Queue.Flare.Focus (train)
open DoubleRelay.Bobbin
open GuardChime
open GuardPrompt (data records)
open GuardPier (Ready Flight)

open Track (machine thin)
open Track.Shape (table)

def middle (P w : Word) := Weave.middle (Weave.stream (machine P).compile (false,w))

theorem append (P u v : Word) : middle P (u++v)=middle P u++middle P v := by
  simp only [middle,Weave.middle,Weave.stream,List.flatMap_append]

theorem size (P w : Word) : (middle P w).length=12*w.length := GuardPrompt.first _ _

theorem collected (P u : Word) :
    Code.emit (p:=table P) (Weave.slot false) (middle P u)=Weave.input (thin u) := by
  have h := (Weave.scanned (machine P).compile false
    (Weave.stream (machine P).compile (false,u))).2
  change _=Weave.input (Weave.turn (machine P).compile (false,u)).2 at h
  rw [Weave.Machine.exactly,Track.halve] at h
  exact h

theorem afterRecords (P u v : Word) :
    (state (table P) (Weave.input (u++v)) (8*(u++v).length+12*u.length)).tape=
      middle P v ++ Weave.input (thin u) := by
  rw [state,←Track.Shape.start,Code.plus,Weave.middleAt]
  change (iterateSource CTS.next
    (⟨Weave.slot false,middle P (u++v)⟩ : CTS.Config (table P)) _).tape=_
  rw [append,←size P u,Code.passBy]
  exact congrArg (fun z => middle P v++z) (collected P u)

theorem generated (P u v : Word) :
    Ready (table P) (Weave.input (u++false::v))
      (8*(u++false::v).length+(12*u.length+2)) := by
  let w := u++false::v
  let k := 8*w.length+12*u.length
  have e : (state (table P) (Weave.input w) k).tape=
      middle P (false::v) ++ Weave.input (thin u) := afterRecords P u (false::v)
  obtain ⟨r,d⟩ := GuardPier.prefaced P v false
  change middle P (false::v)=false::false::true::r at d
  have t := size P (false::v)
  rw [d,List.length_cons,List.length_cons,List.length_cons,List.length_cons] at t
  rw [d,List.cons_append,List.cons_append,List.cons_append] at e
  have a : (state (table P) (Weave.input w) (k+2)).tape=true::(r++Weave.input (thin u)) := by
    rw [state,Code.plus]
    generalize g : iterateSource _ _ k=s
    rw [state,g] at e
    cases s with
    | mk i z =>
      change z=_ at e
      rw [e]
      rfl
  rw [←Nat.add_assoc]
  change Ready (table P) (Weave.input w) (k+2)
  refine ⟨?_,by rw [a];rfl,?_⟩
  · intro j l h
    have q := Track.halt_later (x:=CTS.initial (table P) (Weave.input w)) h
      (Nat.le_of_lt_succ l)
    exact List.cons_ne_nil _ _ (a.symm.trans q)
  rw [a,List.length_cons,List.length_append,Weave.length,Weave.length,Track.thin_length]
  unfold w
  rw [List.length_append,List.length_cons]
  omega

end Rule30.Copper.GuardBoundary
