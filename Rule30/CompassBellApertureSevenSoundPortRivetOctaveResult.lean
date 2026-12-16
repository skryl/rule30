import Rule30.CompassBellApertureSevenSoundPortRivetOctaveTail

/-! Read every command through first emptiness or forever. The
deciding continuation is driven by one physical bit, even on
the histories with one diagnostic edit. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet
namespace Octave
open Compass.Pulse (Word)

def Active (w : Word) (i : Nat) := i≤finish w ∨ Rail.odd w=false
def singletonBit (y : Nat → Row) (m : Nat) := y (decideAt m) (target m)
def nextTape (y : Nat → Row) (w : Word) :=
  (CTS.next (answer w (singletonBit y w.length))).tape

variable {w : Word} {k i : Nat}

theorem complete (w : Word) (h : Active w i) :
    ∃k,Covers w k ∧ index w k=i ∧ view (run (board w)) w.length k=(current w i).tape := by
  obtain ⟨k,e⟩ := covers w i
  have a : Covers w k := by
    by_cases b : k≤endSlot w.length
    · exact .inl b
    obtain ⟨j,rfl⟩ : ∃j : Nat,k=endSlot w.length+j := ⟨k-endSlot w.length,by omega⟩
    rw [endIndex] at e
    exact .inr (h.resolve_left (by omega))
  exact ⟨k,a,e,by rw [aligned _ _ a,e]⟩

theorem transition (w : Word) (h : Covers w (k+1)) :
    let y:=run (board w)
    let c:=current w (index w k)
    view y w.length k=c.tape ∧
    view y w.length (k+1)=(if active w k then CTS.next c else c).tape := by
  have a : Covers w k := h.imp_left (by omega)
  refine ⟨aligned _ _ a,?_⟩
  rw [aligned _ _ h,advance,add]
  cases active w k <;> rfl

theorem generatedHead (w : Word) (l : i<w.length) :
    let y:=run (board w)
    let t:=writeAt w.length i
    let b:=place w.length i
    (current w t).tape.head?=some (y t (b-2)) ∧
    y t (b-2)=w[i] ∧ y (t+1) (b-2)=(!w[i]) ∧
    output (y (t+1)) b=spent bits w[i] ∧
    y t b=datum (w.take i) ∧ y (t+8) (b-6)=datum (w.take (i+1)) := by
  have a := writesAt (initial w) l
  refine ⟨?_,a.1,a.2.2⟩
  have e := freshAt (w.take i) (w[i]::w.drop (i+1))
  rw [←decompose l,List.length_take,Nat.min_eq_left (by omega)] at e
  rw [show current w (writeAt w.length i)=_ from e]
  exact congrArg some a.1.symm

theorem driven {y : Nat → Row} {r : Bool}
    (b : singletonBit y w.length=(!r)) (h : Pin.Verdict y (submit w.length) 0 r) :
    ((∃t,Sound.alarmBit.fires (y t)) ↔ nextTape y w=[]) ∧
    ((∃t,Meter.Thirteen.alarm y t) ↔ nextTape y w=[]) := by
  rw [h.exact.1,h.exact.2,nextTape,b,action]
  cases r <;> simp [cfg,loop]

theorem live (w : Word) :
    let y:=run (board w)
    singletonBit y w.length=datum w ∧ nextTape y w=(current w (finish w)).tape ∧
    (Sound.alarmBit.eventually (board w) ↔ nextTape y w=[]) ∧
    ((∃t,Meter.Thirteen.alarm y t) ↔ nextTape y w=[]) := by
  have b : singletonBit (run (board w)) w.length=datum w := (late (initial w)).2.2.1
  refine ⟨b,?_,driven (w:=w) b (activation (initial w))⟩
  rw [nextTape,b,action,after]

theorem flipDatum (w : Word) (l : i<w.length) :
    let y:=edit (board w) w.length i
    singletonBit y w.length=(!datum w) ∧
    ((∃t,Sound.alarmBit.fires (y t)) ↔ ¬halt w) ∧
    ((∃t,Meter.Thirteen.alarm y t) ↔ ¬halt w) ∧
    ((∃t,Sound.alarmBit.fires (y t)) ↔ nextTape y w=[]) := by
  obtain ⟨_,b,h⟩ := response (initial w) l
  have e : (!Rail.odd w)=true ↔ ¬halt w := by rw [outcome];cases Rail.odd w <;> decide
  exact ⟨b,h.exact.1.trans e,h.exact.2.trans e,(driven (w:=w) b h).1⟩

theorem flipSingleton (w : Word) :
    let y:=veto (board w) w.length
    singletonBit y w.length=(!datum w) ∧
    ((∃t,Sound.alarmBit.fires (y t)) ↔ ¬halt w) ∧
    ((∃t,Meter.Thirteen.alarm y t) ↔ ¬halt w) ∧
    ((∃t,Sound.alarmBit.fires (y t)) ↔ nextTape y w=[]) := by
  obtain ⟨_,b,h⟩ := decisive (initial w)
  have e : (!Rail.odd w)=true ↔ ¬halt w := by rw [outcome];cases Rail.odd w <;> decide
  exact ⟨b,h.exact.1.trans e,h.exact.2.trans e,(driven (w:=w) b h).1⟩

end Octave

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
