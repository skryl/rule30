import Rule30.WatchHeadCanalTwinNorWriteEdit

/-! The observed heads and append enact exactly three commands of
the fixed cyclic tag rule (0,1,01), from phase zero and back.
The variable mode commits its appended bit to an editable site. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.TwinNor.Write
open Rule30.CyclicScan
open Twin (Bits Update after Station)
open Meter.Thirteen.Cycle (program)
open Flare.Focus.Path (state)
open Compass.Pulse (Word)
set_option Elab.async false

def Triple (w r : Word) :=
  ∀u : Word,
    [(state program (w++u) 0).tape.head?,(state program (w++u) 1).tape.head?,
      (state program (w++u) 2).tape.head?]=w.map some ∧
    state program (w++u) 3=CTS.initial program (u++r)

def push (z : Bits) : Bits := (!z.2,z.1)
def reverse (z : Bits) : Bits := (!z.2,!z.1)
def command (m : Mode) : Instruction :=
  (m,if m=send then push else if m=one then reverse else id)

variable {x y : Row} {z : Bits} {m : Mode} {f : Update}

theorem exactThree (m : Mode) (z : Bits) : Triple (consumed m z) (appended m z) := by
  intro u
  by_cases l : m=drain
  · rw [consumed,appended,if_pos l,if_pos l,List.append_nil]
    exact ⟨rfl,by simp [state,iterateSource,CTS.initial,CTS.next,program,letter]⟩
  rw [consumed,appended,if_neg l,if_neg l]
  generalize (if m=send then !z.2 else decide (m=one))=a
  cases a <;> exact ⟨rfl,by simp [state,iterateSource,CTS.initial,CTS.next,program,letter]⟩

theorem triple (h : Station x (control m f y) z) :
    Triple (heads x) (appendAt x) := by
  rw [read h,append h]
  exact exactThree m z

theorem commit (h : Station x (control send push y) z) :
    heads x=letter (!z.2) ∧ appendAt x=[!z.2] ∧
      run x 209 (-89)=(!z.2) ∧ run x 209 (-93)=z.1 ∧
      Station (after x 209 (-99)) y (push z) := by
  have g := step h
  have u := g.2.atCells
  exact ⟨read h,append h,u.1,u.2.1,g⟩

theorem edit (h : Station x (control send push y) z) (w : Bits) :
    Station (replace (after x 209 (-99)) 0 w) y w := by
  have g := step h
  have q : replace (after x 209 (-99)) 0 w=
      ForwardLoom.Braid.edit (ForwardLoom.Braid.edit (after x 209 (-99)) 10 w.1) 6 w.2 := rfl
  rw [q]
  exact (g.high w.1).low w.2

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.TwinNor.Write
