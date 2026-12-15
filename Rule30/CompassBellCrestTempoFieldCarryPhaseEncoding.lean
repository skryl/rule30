import Rule30.CompassBellCrestTempoFieldCarryPhaseUnique

/-! An encoding on literal cyclic tag tapes. The parser takes
one data position from each eight-cell block before the final block.
The simulation covers the well-formed language of input words. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Phase
open Pulse (Word)

def extract : Word → Word
  | _::_::b::_::_::_::_::_::v => if v.isEmpty then [] else b::extract v
  | _ => []
def configure : Compiler := fun tape => installer (extract tape)
def encoding := code configure

theorem unpack (w : Word) : extract (input w)=w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    have h : (input w).isEmpty=false := by
      cases w <;> rfl
    rw [input]
    change extract (false::(!b)::b::false::false::false::false::false::input w)=_
    rw [extract,h,if_neg (by decide),ih]

theorem literal (w : Word) : encoding.row (input w)=seed w := by
  rw [encoding,encoded,seed,encoded]
  unfold configure
  rw [unpack]

theorem extent (w : Word) :
    (encoding.data (input w)).length=151+15637*(w.length/128+w.length+1) := by
  rw [encoding,width,configure,unpack,installer,count]

theorem begins (w : Word) :
    sim.Rel (CTS.initial program (input w)) (encoding.row (input w)) := by
  rw [literal]
  exact init w

theorem detects (w : Word) :
    Prefix.alarm.eventually (encoding.row (input w)) ↔
    Halts CTS.next target.marked (CTS.initial program (input w)) :=
  (sim.correct (begins w)).symm

theorem oscillator (w : Word) (i : Nat) :
    Column.Heartbeat.breaks (encoding.row (input w)) i ↔
    Halts CTS.next target.marked (CTS.initial program (input w)) ∧
      i=314+30580*(w.length/128+w.length+1) := by
  rw [literal,alarm,deadline,dateAt,count]
  rfl

theorem repeater (w : Word) (i : Nat) :
    Column.Heartbeat.breaks (seed w) i ↔
      mark (scene w (probe w)) (spot w w) ∧ i=deadline w := by
  rw [alarm,(lastRead w).2,(checkPath w).1,testTerminal,marked]

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Phase
