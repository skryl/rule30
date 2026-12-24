import Rule30.QueueDialTintPath
import Rule30.PentaCM

/-! The scheduled test is exact for the fixed CM2 compilation.
Without the gate, even the entire stationary packet stream (including
all first-visit flags) cannot distinguish two raw words of equal length
on that very same five-rule table. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Tint
open Pulse (Word)
set_option Elab.async false
set_option maxRecDepth 3600
set_option maxHeartbeats 600000

abbrev fires (p : CTS.Program) (w : Word) := alarm p w (output p w)

theorem fixed (p : Two.CM.Table) (s : Two.CM.State) :
    fires Penta.Fixed.source (Penta.CM.input p s) ↔ Two.CM.Terminates p s :=
  (complete ..).trans (Penta.CM.terminates p s)

theorem sameLength (p : CTS.Program) (u v : Word) (h : u.length=v.length) :
    output p u=output p v := by
  funext s
  apply equal
  simp only [Wake.seedTime,Gauge.scale,Cursor.starts,Cursor.initial,h]

def finiteWord := Penta.Binary.input [3]
def endlessWord := Penta.Binary.input [0]

theorem mismatch (P : Penta.Tape) :
    let p := Penta.Binary.source P
    output p finiteWord=output p endlessWord ∧
    fires p finiteWord ∧ ¬fires p endlessWord := by
  intro p
  refine ⟨sameLength p _ _ rfl,?_,?_⟩
  · exact (complete ..).mpr ((Penta.Binary.correct P [3]).mpr ⟨1,rfl⟩)
  intro g
  obtain ⟨n,f⟩ := (Penta.Binary.correct P [0]).mp ((complete ..).mp g)
  have a : Penta.turns P ⟨0,[0]⟩ n=⟨0,[0]⟩ := by
    clear f
    induction n with
    | zero => rfl
    | succ n ih => rw [Penta.turns,ih];rfl
  rw [a] at f
  contradiction

theorem impossible :
    ¬∃test : (Nat → Option Packet) → Prop,∀w,
      test (output Penta.Fixed.source w) ↔ fires Penta.Fixed.source w := by
  rintro ⟨test,g⟩
  have e : output Penta.Fixed.source finiteWord=output Penta.Fixed.source endlessWord ∧
      fires Penta.Fixed.source finiteWord ∧ ¬fires Penta.Fixed.source endlessWord :=
    mismatch (Penta.Five.payload DoubleRelay.Bobbin.Universal.program)
  have h := (g finiteWord).mpr e.2.1
  rw [e.1] at h
  exact e.2.2 ((g endlessWord).mp h)

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Tint
