import Rule30.CopperFugueField

/-! The fixed column is watched from tick zero. The ordinary result is exact for all proposed words, including all incorrect guesses. One diagnostic edit at the physical decision inverts the verdict. -/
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

variable (P u : Word) (x : Ticket)

def trial :=
  Mill.splice (trace (board P u x) 2)
    (trace ((install P u x).edited (moment P u x+10) (pin P u x)) 2) (moment P u x+10)

theorem edited :
    trial P u x=(install P u x).join
      (Loom.column (install P u x).stage (min (A P u x) (B P u x)) true) := by
  funext t
  let q := install P u x
  rw [trial,←delay,Seal.Layout.join,Mill.splice,Mill.splice]
  by_cases a : t<q.delay
  · rw [if_pos a,if_pos (by change t<q.delay+10;omega)]
    rfl
  rw [if_neg a,Loom.column,Mill.splice]
  by_cases b : t<q.delay+10
  · rw [if_pos b,if_pos (show t-q.delay<10 by omega),Seal.Layout.stage,trace,trace,
      ←run_add,Nat.add_sub_of_le (Nat.le_of_not_gt a)]
    rfl
  rw [if_neg b,if_neg (show ¬t-q.delay<10 by omega),Loom.change,if_pos rfl,
    Seal.Layout.stage,←run_add,Nat.sub_sub]
  rfl

variable {P u x}

theorem hot (h : accepted P u x) :
    Hit (trace (board P u x) 2) (deadlineAt P u x) ∧ Quiet (trial P u x) := by
  have a := (equality P u x).mpr h
  obtain ⟨s,t⟩ := (Loom.decision (overlap P u x)
    (separated P u x).1 (separated P u x).2).2.1 a
  rw [deadlineAt,←delay,edited,show min (A P u x) (B P u x)=A P u x by omega]
  exact ⟨(install P u x).shiftHit s,(install P u x).joinQuiet t⟩

theorem cold (h : ¬accepted P u x) :
    Quiet (trace (board P u x) 2) ∧
      Hit (trial P u x) (moment P u x+deadline (min (A P u x) (B P u x))) := by
  obtain ⟨s,t⟩ := (Loom.decision (overlap P u x)
    (separated P u x).1 (separated P u x).2).2.2 (mt (equality P u x).mp h)
  rw [edited,←delay]
  exact ⟨(install P u x).shiftQuiet s,(install P u x).joinHit t⟩

theorem decision (P u : Word) (x : Ticket) : fires (board P u x) ↔ accepted P u x := by
  refine ⟨fun g => ?_,fun h => ⟨_,(hot h).1.first.1⟩⟩
  obtain ⟨t,l⟩ := g
  exact Classical.byContradiction fun e => (cold e).1.absent t l

theorem causation (P u : Word) (x : Ticket) :
    (run (board P u x) (moment P u x+10) (pin P u x)=true ↔ fires (board P u x)) ∧
    ((∃t,double (trial P u x) t) ↔ ¬fires (board P u x)) := by
  rw [joined,decide_eq_true_eq,decision,equality]
  refine ⟨Iff.rfl,?_,fun e => ⟨_,(cold e).2.first.1⟩⟩
  rintro ⟨t,l⟩ h
  exact (hot h).2.absent t l

end Rule30.Copper.Fugue
