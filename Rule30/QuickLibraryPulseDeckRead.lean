import Rule30.QuickLibraryPulseDeckData
import Rule30.QuickLibraryPulseDeckCap

/-!
A selected bit and its unselected partner survive the same reset.
A first probe recovers the unselected bit. A second tests the
original selection if the first result is zero.
-/
namespace Rule30.Quick.Seven.Library.Pulse.Deck.PairRead
open Watched.Control (Rail)

def input (a : Bool) := load a 58330
def saved (a l r : Bool) := (Card.slot l r).next (input a)
def cleared (a l r : Bool) := (Card.slot false false).next (saved a l r)
def retested (a l r : Bool) := Card.probe.next (cleared a l r)

def other (a l r : Bool) := select a r l
def result (a l r : Bool) := !other a l r && select a l r

theorem valid (a : Bool) : Reg a (input a) := loaded _ _

theorem retained (a l r : Bool) : Reg (select a l r) (saved a l r) :=
  (valid a).next (.slot l r)

theorem reset (a l r : Bool) : Reg false (cleared a l r) := by
  have v := (retained a l r).next (.slot false false)
  simpa [Card.out,select] using v

set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

/-- All eight combinations use the same initial word from site 13. -/
theorem reads (a l r : Bool) :
    sense (cleared a l r)=other a l r ∧
    response (retested a l r >>> 13)=select a l r ∧
    sense (retested a l r)=(other a l r || select a l r) := by
  cases a <;> cases l <;> cases r <;> decide +kernel

theorem first (a l r : Bool) : Reg (other a l r) (retested a l r) := by
  have v := (reset a l r).next .probe
  rw [Card.out,(reads a l r).1] at v
  exact v

theorem second (a l r : Bool) : Reg (result a l r) (Card.probe.next (retested a l r)) := by
  have v := (first a l r).next .probe
  rw [Card.out,(reads a l r).2.2] at v
  have e : (!other a l r && (other a l r || select a l r))=result a l r := by
    unfold result
    cases other a l r <;> simp
  rw [e] at v
  exact v

/-- Separate comparison. Only the register cells are replaced. -/
def compare (a l r v : Bool) := load v (retested a l r >>> 13)

theorem unchanged (a l r v : Bool) (i : Nat) (hi : 13≤i) :
    (compare a l r v).testBit i=(retested a l r).testBit i := by
  obtain ⟨j,rfl⟩ : ∃ j, i=13+j := ⟨i-13,by omega⟩
  rw [compare,load_high,Nat.testBit_shiftRight]

theorem comparison (a l r v : Bool) :
    Reg (!v && select a l r) (Card.probe.next (compare a l r v)) := by
  have ok := (loaded v (retested a l r >>> 13)).next .probe
  rw [Card.out] at ok
  cases v with
  | false =>
    rw [←(reads a l r).2.1]
    exact ok
  | true => exact ok

/-- A continuation prepared in the same way for all eight runs. -/
def program (l r : Bool) (tail : Script) : Script
  | 0 => .slot l r
  | 1 => .slot false false
  | 2 => .probe
  | 3 => .probe
  | i+4 => tail i

theorem at_four (a l r : Bool) (tail : Script) :
    word (program l r tail) (input a) 4=Card.probe.next (retested a l r) := rfl

theorem control_four (a l r : Bool) (tail : Script) :
    control (program l r tail) (input a) 4=result a l r := (second a l r).bit

/-- This configuration has enough left rail for the four cards. -/
def issue (a l r : Bool) (p : Rail) :=
  seed ((Card.slot l r).emit ((Card.slot false false).emit
    (Card.probe.emit (Card.probe.emit p)))) (input a)

theorem after_three (a l r : Bool) (p : Rail) :
    run (issue a l r p) 312=seed (Card.probe.emit p) (retested a l r) := by
  have u : Ready (issue a l r p) (.slot l r)
      ((Card.slot false false).emit (Card.probe.emit (Card.probe.emit p))) a (input a) :=
    ⟨valid a,seed_left _ _,seed_data _ _⟩
  have v : Ready (seed ((Card.slot false false).emit (Card.probe.emit (Card.probe.emit p)))
      (saved a l r)) (.slot false false) (Card.probe.emit (Card.probe.emit p))
      (select a l r) (saved a l r) :=
    ⟨retained a l r,seed_left _ _,seed_data _ _⟩
  have d : Ready (seed (Card.probe.emit (Card.probe.emit p)) (cleared a l r))
      .probe (Card.probe.emit p) false (cleared a l r) :=
    ⟨reset a l r,seed_left _ _,seed_data _ _⟩
  rw [show 312=104+104+104 by decide,run_add,run_add,u.execute,←saved,v.execute,←cleared,d.execute]
  rfl

theorem both (a l r : Bool) (p : Rail) :
    let x := issue a l r p
    run x 26 7=a ∧ run x 26 8=l ∧ run x 26 6=r ∧
    run x 104 2=select a l r ∧ run x 208 2=false ∧
    run x 220 12=other a l r ∧ run x 312 2=other a l r ∧
    run x 324 12=(other a l r || select a l r) ∧ run x 416 2=result a l r := by
  have u : Ready (issue a l r p) (.slot l r)
      ((Card.slot false false).emit (Card.probe.emit (Card.probe.emit p))) a (input a) :=
    ⟨valid a,seed_left _ _,seed_data _ _⟩
  have v : Ready (seed ((Card.slot false false).emit (Card.probe.emit (Card.probe.emit p)))
      (saved a l r)) (.slot false false) (Card.probe.emit (Card.probe.emit p))
      (select a l r) (saved a l r) :=
    ⟨retained a l r,seed_left _ _,seed_data _ _⟩
  have d : Ready (seed (Card.probe.emit (Card.probe.emit p)) (cleared a l r))
      .probe (Card.probe.emit p) false (cleared a l r) :=
    ⟨reset a l r,seed_left _ _,seed_data _ _⟩
  have q : Ready (seed (Card.probe.emit p) (retested a l r)) .probe p
      (other a l r) (retested a l r) :=
    ⟨first a l r,seed_left _ _,seed_data _ _⟩
  obtain ⟨ra,rl,rr⟩ := u.addressed
  have two : run (issue a l r p) 208=seed (Card.probe.emit (Card.probe.emit p)) (cleared a l r) := by
    rw [show 208=104+104 by decide,run_add,u.execute,←saved,v.execute];rfl
  refine ⟨ra,rl,rr,u.result,?_,?_,?_,?_,?_⟩
  · rw [two];exact d.control
  · rw [show 220=208+12 by decide,run_add,two,d.sample,(reads a l r).1]
  · rw [after_three];exact q.control
  · rw [show 324=312+12 by decide,run_add,after_three,q.sample,(reads a l r).2.2]
  rw [show 416=312+104 by decide,run_add,after_three]
  exact (q.armed.atTime 104 2).trans (second a l r).bit

theorem replaced (a l r v : Bool) (p : Rail) (i : Int) (hi : i<0 ∨ 13≤i) :
    seed (Card.probe.emit p) (compare a l r v) i=run (issue a l r p) 312 i := by
  rw [after_three,seed,seed]
  split
  · rfl
  exact unchanged a l r v _ (by omega)

theorem changed (a l r v : Bool) (p : Rail) :
    run (seed (Card.probe.emit p) (compare a l r v)) 104=
      seed p (Card.probe.next (compare a l r v)) ∧
    run (seed (Card.probe.emit p) (compare a l r v)) 104 2=(!v && select a l r) := by
  have stage : Ready (seed (Card.probe.emit p) (compare a l r v)) .probe p v
      (compare a l r v) := ⟨loaded _ _,seed_left _ _,seed_data _ _⟩
  exact ⟨stage.execute,(stage.armed.atTime 104 2).trans (comparison a l r v).bit⟩

end Rule30.Quick.Seven.Library.Pulse.Deck.PairRead
