import Rule30.CompassBellCrestTempoFieldCarryPhaseEdit

/-! Separate from the phase edit, the two raw Queue taps can be
toggled at their own ordinary dates. Both individual changes are
decisive at every data card. On a positive terminal probe either
single change suppresses the stationary report permanently. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Phase
open Pulse (Word)

theorem changedData (a b e f : Bool) :
    (toggle b).changed a e f=((a^^e)^^(b^^f)) := by
  cases a <;> cases b <;> cases e <;> cases f <;> decide

theorem changedProbe (a e f : Bool) : last.changed a e f=((a^^e)&&(!f)) := by
  cases a <;> cases e <;> cases f <;> decide

theorem editedParity (u v : Word) (b e f : Bool) :
    (((parity u^^e)^^(b^^f))^^parity v)=((parity (u++b::v)^^e)^^f) := by
  rw [parityAppend,parity]
  cases parity u <;> cases parity v <;> cases e <;> cases f <;> cases b <;> decide

theorem dataRaw (u v : Word) (b e f : Bool) :
    let w := u++b::v
    FieldBeat.clock (history (seed w) (leading w u) (toggle b) (remaining v) false e f)
      (deadline w) ((parity w^^e)^^f) := by
  have g := physical (u++b::v)
  rw [decompose] at g
  have h := g.diagnostic e f
  rw [led,changedData,left,editedParity,←decompose] at h
  exact h

theorem probeRaw (w : Word) (e f : Bool) :
    FieldBeat.clock (history (seed w) (leading w w) last [] false e f)
      (deadline w) ((parity w^^e)&&(!f)) := by
  have g := physical w
  rw [endDeck] at g
  have h := g.diagnostic e f
  rw [led,changedProbe,eval,←endDeck] at h
  exact h

theorem dataRawBreaks (u v : Word) (b e f : Bool) (i : Nat) :
    let w := u++b::v
    FieldBeat.breaks (history (seed w) (leading w u) (toggle b) (remaining v) false e f) i ↔
      ((parity w^^e)^^f)=true ∧ i=deadline w := (dataRaw u v b e f).time i

theorem probeRawBreaks (w : Word) (e f : Bool) (i : Nat) :
    FieldBeat.breaks (history (seed w) (leading w w) last [] false e f) i ↔
      ((parity w^^e)&&(!f))=true ∧ i=deadline w := (probeRaw w e f).time i

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Phase
