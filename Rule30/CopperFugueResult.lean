import Rule30.CopperFugueLanguage

/-! The fixed eight-phase interpreter has a stationary transcript verifier with no external command reader. Existence of a finite proposed transcript is essential here. Different proposals use different initial patches. -/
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

open Track.Latch
variable {n : Nat} (p : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n))

def start (x : Ticket) := (encoder Fixed.P).row (seedWord (Fixed.tape p s) x)

theorem installed (x : Ticket) : start p s x=board Fixed.P (Fixed.tape p s) x :=
  initialized _ _ _

theorem fixed :
    (∃x,fires (start p s x)) ↔ Halts (Two.step p) (Two.stopped p) s := by
  simp only [installed]
  constructor
  · rintro ⟨_,h⟩
    exact sound (Fixed.correct p s) h
  exact complete (Fixed.correct p s)

theorem quiet (h : ¬Halts (Two.step p) (Two.stopped p) s) (x : Ticket) :
    Quiet (trace (start p s x) 2) := by
  rw [installed]
  exact (cold (P:=Fixed.P) (u:=Fixed.tape p s) (x:=x)
    (fun g => h (sound (Fixed.correct p s) ((decision _ _ _).mpr g)))).1

theorem exact (x : Ticket) :
    fires (start p s x) ↔
    heads x=history (initial Fixed.P (Fixed.word p s)) (rank x) ∧
    iterateSource CTS.next (initial Fixed.P (Fixed.word p s)) (rank x)=seed Fixed.P := by
  rw [installed]
  exact exactAlarm (Fixed.correct p s) x

theorem clocked (x : Ticket) (h : fires (start p s x)) :
    let P := Fixed.P
    let u := Fixed.tape p s
    let q := install P u x
    run q.board (moment P u x+10) (pin P u x)=true ∧
    Quiet (trial P u x) ∧
    Mill.First (double (trace q.board 2)) (deadlineAt P u x) ∧
    moment P u x+10<q.visit (rank x) ∧
    q.visit (rank x)+1<deadlineAt P u x ∧ deadlineAt P u x<q.visit (rank x+1) ∧
    parse q.runner (Queue.Fast.raw q.p).length (frame q.board (q.visit (rank x)))
      (rank x) terminal=true ∧
    ∀i≥rank x,∀m w,¬parse q.runner m (q.sample (moment P u x+10) (pin P u x) i) i w=true := by
  rw [installed] at h
  exact broad (Fixed.correct p s) (large Fixed.alphabet Fixed.controller (Fixed.cells p s)) h

theorem every (h : Halts (Two.step p) (Two.stopped p) s) :
    ∃x,∀y,fires (start p s y) ↔ ∃i,y=extend x i := by
  simp only [installed]
  exact language (Fixed.correct p s) h

end Rule30.Copper.Fugue
