import Rule30.CopperFugueWindow

/-! For every eight-phase emitter the fixed column reports precisely a genuine terminal transcript. The actual tag execution, all parses and all launch waits coexist on the very same orbit. -/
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

variable {P v : Word} {x : Ticket} {H : Prop}

theorem length_bound {u : Word} (h : accepted P u x) : u.length≤rank x+8 := by
  have e := congrArg List.length h
  rw [left,right,List.length_append,List.length_append,size,
    show terminal.length=8 from rfl] at e
  unfold rank
  omega

variable (e : Emitter P v H)
include e

theorem real (j : Nat) : live (table P) (Weave.input v) j :=
  fun i _ => e.ongoing i

theorem exactAlarm (x : Ticket) :
    fires (board P (Weave.input v) x) ↔
      heads x=history (initial P v) (rank x) ∧
      iterateSource CTS.next (initial P v) (rank x)=seed P :=
  (decision P _ x).trans (verifies e x)

theorem sound (g : fires (board P (Weave.input v) x)) : H :=
  e.explicit.mp ⟨_,Track.Latch.sample P ((exactAlarm e x).mp g).2⟩

theorem growing (h : accepted P (Weave.input v) x) (n : 0<x.length) :
    long (Weave.input v) x := by
  have a : 12≤(records P x).length := by
    cases x with
    | nil => contradiction
    | cons w x =>
      cases v with
      | nil => exact False.elim (e.ongoing 0 rfl)
      | cons b v =>
        rw [accepted,left,right,heads,List.flatMap_cons,List.append_assoc,Weave.input,
          List.flatMap_cons,List.append_assoc] at h
        have q : w.val=Weave.letter b := List.append_inj_left h
          (by rw [w.property];cases b <;> rfl)
        have g : (foot P w).length=12 := by rw [foot,q];cases b <;> rfl
        rw [records,List.flatMap_cons,List.length_append,g]
        omega
  have c := congrArg List.length h
  rw [left,right,List.length_append,List.length_append,size,
    show terminal.length=8 from rfl] at c
  unfold long rank
  omega

theorem progress (x : Ticket) (j : Nat) :
    let q := install P (Weave.input v) x
    (∀i w,parse q.runner (Queue.Fast.raw (table P)).length (frame q.board (q.visit j)) i w=true ↔
      j=i ∧ w=(iterateSource CTS.next (initial P v) j).tape) ∧
    ∃t,0<t ∧ (∀z,Move q.runner (shape (table P)) (frame q.board (q.visit j)) z ↔ z=t) ∧
      q.visit j+Seal.period (table P) (Weave.input v)*t=q.visit (j+1) := by
  let q := install P (Weave.input v) x
  obtain ⟨t,p,g,d,_⟩ := q.advance j (real e _)
  exact ⟨(q.parseAt _ (real e _)).2,t,p,g,d⟩

end Rule30.Copper.Fugue
