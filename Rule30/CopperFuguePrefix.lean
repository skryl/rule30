import Rule30.CopperPianoResult
import Rule30.CopperLoomLace
import Rule30.QueueDialSealEdit

/-! One correspondence equation verifies an unbounded number of cyclic-tag commands on any never-empty source. The proposed word is the complete genuine queue history precisely when both tape strings match with the prescribed remainder. -/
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

variable {p : CTS.Program}

/-- Used in the proof to describe the literal head stream. The encoder never calls this. -/
def history (c : CTS.Config p) : Nat → Word
  | 0 => []
  | k+1 => c.tape.headD false :: history (CTS.next c) k

theorem count (c : CTS.Config p) (k : Nat) : (history c k).length=k := by
  induction k generalizing c with
  | zero => rfl
  | succ k ih => rw [history,List.length_cons,ih]

def ongoing (c : CTS.Config p) := ∀j,(iterateSource CTS.next c j).tape≠[]

theorem step {c : CTS.Config p} (a : ongoing c) : ongoing (CTS.next c) :=
  fun j => a (j+1)

private theorem pop (i : Code.Position p) (b : Bool) (u : Word) :
    CTS.next (⟨i,b::u⟩ : CTS.Config p)=
      ⟨Code.shift i 1,u++if b then p.rules i else []⟩ := by
  cases b
  · rw [if_neg (by decide : false≠true),List.append_nil];rfl
  rfl

/-- A single equation checks the whole transcript, including the final tape. -/
theorem check (c : CTS.Config p) (a : ongoing c) (w t : Word) :
    w++t=c.tape++Code.emit c.phase w ↔
      w=history c w.length ∧ t=(iterateSource CTS.next c w.length).tape := by
  induction w generalizing c with
  | nil => simp [history,Code.emit,iterateSource]
  | cons b w ih =>
    have z : c.tape≠[] := a 0
    have g := ih _ (step a)
    cases c with
    | mk i v =>
      cases v with
      | nil => exact False.elim (z rfl)
      | cons d v =>
        simp only [List.cons_append,Code.emit,List.cons.injEq,List.length_cons,history,
          List.headD_cons,iterateSource]
        rw [pop] at g
        by_cases eq : b=d
        · subst b
          rw [pop]
          simp only [List.append_assoc] at g
          simp only [true_and,g]
        simp only [eq,false_and]

end Rule30.Copper.Fugue
