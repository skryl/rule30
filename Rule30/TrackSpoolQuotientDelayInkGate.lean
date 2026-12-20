import Rule30.TrackSpoolQuotientDelaySpreadMark
import Rule30.TrackSpoolQuotientDelayPaceChargeWide

/-!
Two generated heads write the compacted unary append to a pair of
blank cells in thirteen ordinary ticks. All four independent edits of
the two head sites work on each of the four actual surrounding words.
The words may be followed by arbitrary eastern and western data.
-/
namespace Rule30.TrackSpool.Quotient.Delay.Spread.Ink
open Order (Word)
open LampStop.Octave.Half
open HiddenTile HiddenFollow.Phase
open HiddenTile.Relay (put)
open Ruler (frame)
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 5000

def low (b : Bool) := 0x242+32*b.toNat
def header (a b : Bool) := 1024*(Pace.Charge.word a % 2^27)+low b
def changed (a b e f : Bool) :=
  Cascade.change (Cascade.change (header a b) 18 e) 5 f
def alter (x : Row) (e f : Bool) := put (put x 8 e) (-5) f
def Written (x : Row) (e f : Bool) :=
  x (-10)=(e || f) ∧ x (-6)=(e && f)

theorem checked : ∀a b : Bool,
    (header a b).testBit 18=a ∧ (header a b).testBit 5=b ∧
    (header a b).testBit 0=false ∧ (header a b).testBit 4=false ∧
    ∀e f : Bool, let y := Select.advance (changed a b e f) 13
                 y.testBit 0=(e || f) ∧ y.testBit 4=(e && f) := by
  decide +kernel

variable {x : Row} {a b : Bool}

theorem join (l : Strip x (-10) 10 (low b))
    (r : Strip x 0 (Pace.Charge.room a) (Pace.Charge.word a)) :
    Strip x (-10) 37 (header a b) :=
  HiddenTile.Pace.join l (r.trim (m:=27) (by cases a <;> decide) rfl)
    (by cases b <;> decide)

theorem setup (h : Strip x (-10) 37 (header a b)) :
    x 8=a ∧ x (-5)=b ∧ x (-10)=false ∧ x (-6)=false := by
  obtain ⟨s,t,u,v,_⟩ := checked a b
  exact ⟨(h 18 (by decide)).trans s,(h 5 (by decide)).trans t,(h 0 (by decide)).trans u,
    (h 4 (by decide)).trans v⟩

theorem causal (h : Strip x (-10) 37 (header a b)) (e f : Bool) :
    Written (frame (alter x e f) 13) e f := by
  have g : Strip (alter x e f) (-10) 37 (changed a b e f) :=
    Cascade.edit (Cascade.edit h 18 e) 5 f
  obtain ⟨c,d⟩ := (checked a b).2.2.2.2 e f
  exact ⟨((Select.steps g 13) 0 (by decide)).trans c,((Select.steps g 13) 4 (by decide)).trans d⟩

theorem normal (h : Strip x (-10) 37 (header a b)) :
    Written (frame x 13) a b := by
  have k := causal h a b
  obtain ⟨u,v,_⟩ := setup h
  have y : alter x a b=x := by
    funext i
    rw [alter,put,put]
    split
    · subst i;exact v.symm
    split
    · subst i;exact u.symm
    rfl
  rwa [y] at k

end Rule30.TrackSpool.Quotient.Delay.Spread.Ink
