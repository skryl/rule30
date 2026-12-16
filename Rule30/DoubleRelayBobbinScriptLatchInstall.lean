import Rule30.DoubleRelayBobbinScriptLatchContact

/-! The modified source runs forever on both branches. Every opening exists, and a single detected pulse and a recurrent signal are each equivalent to halting of the original script machine. -/
namespace Rule30.DoubleRelay.Bobbin.Script.Latch
open Track (Kind Controller Ready kind count sweep entry)
open Weave.Counter (Safe Move)
open Deck (Cell Item)
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

namespace Install
open Track (Alphabet)
open Rotor.Front.Pair.Compass

variable {Q : Type} (a : Alphabet (Cell Q)) (p : Program Q) (s : Config Q)

def payload := a.program (controller p)
def source := Track.Shape.table (payload a p)
def seed := Weave.input (a.input (controller p) (Deck.input s))
def encoding := Queue.code (source a p)
def depth := (Queue.data (source a p)).length
def board := (encoding a p).row (seed a p s)

theorem safe (k : Nat) :
    Good p (iterateSource (Track.step (controller p)) (Deck.input s) k) := by
  have h (w : List (Cell Q)) (g : Good p w) :
      Good p (iterateSource (Track.step (controller p)) w k) := by
    induction k generalizing w with
    | zero => exact g
    | succ k ih => exact ih _ (next g)
  exact h _ (loaded p s)

theorem perpetual :
    ¬Halts CTS.next CTS.halted (CTS.initial (source a p) (seed a p s)) := by
  intro e
  have l := (a.correct (controller p) (nonempty p) (Deck.present s)
    (fun n _ => ready (safe p s n))).mp e
  obtain ⟨n,g⟩ := l
  exact (safe p s n).active g

theorem openings (n : Nat) : ∃t, Track.Contact.Open 8 (depth a p) (board a p s) n t :=
  Track.Contact.opens (p:=source a p) (w:=seed a p s) (n:=n)
    (fun h => perpetual a p s ⟨n,h⟩)

theorem commands :
    let x := CTS.initial (source a p) (seed a p s)
    let h := Halts (step p s.tape) (stopped p) s
    ((∃t,0<(watch a.h x init t).2.hits) ↔ h) ∧ (Accumulates a.h x init ↔ h) := by
  have r := detects a (loaded p s) (a.represents (controller p) (Deck.present s))
  exact ⟨r.1.trans (Deck.correct p s).2,r.2.trans (Deck.correct p s).2⟩

theorem moving :
    let x := board a p s
    let h := Halts (step p s.tape) (stopped p) s
    ((∃n t,Ring a.h 8 (depth a p) x n t) ↔ h) ∧
    (Often a.h 8 (depth a p) x ↔ h) := by
  dsimp only
  have u : Halts (step p s.tape) (stopped p) s →
      Often a.h 8 (depth a p) (board a p s) :=
    fun e => often (q:=source a p) (w:=seed a p s) ((commands a p s).2.mpr e)
  have t : Often a.h 8 (depth a p) (board a p s) →
      ∃n t,Ring a.h 8 (depth a p) (board a p s) n t := by
    intro e
    obtain ⟨n,t,_,v⟩ := e 0
    exact ⟨n,t,v⟩
  have d : (∃n t,Ring a.h 8 (depth a p) (board a p s) n t) →
      Halts (step p s.tape) (stopped p) s := by
    rintro ⟨n,t,v⟩
    exact (commands a p s).1.mp ⟨_,reported (q:=source a p) (w:=seed a p s) v⟩
  exact ⟨⟨d,fun e => t (u e)⟩,⟨fun e => d (t e),u⟩⟩

end Install

end Rule30.DoubleRelay.Bobbin.Script.Latch
