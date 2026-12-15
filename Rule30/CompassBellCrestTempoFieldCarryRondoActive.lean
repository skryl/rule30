import Rule30.CompassBellCrestTempoFieldCarryRondoRejected

/-! On every station a correct marker produces an actual active singleton and then emptiness. Any incorrect assignment prevents all such singleton parses at every future tick. -/
namespace Rule30.ForwardLoom.Rondo
open Rotor.Front.Pair.Compass.Queue
open Rotor.Front.Pair.Compass.Pulse (Word)
open Tower.Sentry
open Canal (Lower lay Stage crossing trace Pulse Off)
open Canal.Chime (Input key)
open Packet (Has)
open Watched.Control.Seven.Edge.Sound.Port (West)

open Canal.Chime (splice)

variable {x : Row} {b : Int} {T : Nat} {w : Input}

def series (x : Row) (b : Int) (T : Nat) (w : Input) := splice x (T+24) (modified x b T w)

theorem Arrival.nominal (a : Arrival x (b+41) T) : series x b T key=run x := by
  have h := ((a.switch key).2.1 rfl).1
  funext t
  rw [series,splice,h]
  split
  · rfl
  rw [←run_add,show T+24+(t-(T+24))=t by omega]

theorem Arrival.banned (a : Arrival x (b+41) T) (h : w≠key) (i : Nat) :
    ¬Signature (series x b T w i) b := by
  rw [series,splice]
  split
  · exact a.before (by omega)
  rw [modified,run_add]
  exact mute a.2 h _

theorem Arrival.responds (a : Arrival x (b+41) T) (v : Input) :
    let y := series x b T v
    ((∃t,Signature (y t) b) ↔ v=key) ∧
    ((∃t,Popped (y t) b) ↔ v=key) ∧
    ((∃t,Drains (y t) b) ↔ v=key) := by
  dsimp only
  by_cases h : v=key
  · rw [h,a.nominal]
    have p := a.drains.1
    exact ⟨iff_of_true ⟨_,p.popped.signature⟩ rfl,iff_of_true ⟨_,p.popped⟩ rfl,
      iff_of_true ⟨_,p⟩ rfl⟩
  refine ⟨iff_of_false ?_ h,iff_of_false ?_ h,iff_of_false ?_ h⟩
  · rintro ⟨i,e⟩
    exact a.banned h i e
  · rintro ⟨i,e⟩
    exact a.banned h i e.signature
  rintro ⟨i,e⟩
  exact a.banned h i e.popped.signature

theorem Wired.trigger (a : Wired x T) (v : Input) :
    let y := movie x T v
    ((∃t,Signature (y t) 0) ↔ v=key) ∧
    ((∃t,Popped (y t) 0) ↔ v=key) ∧
    ((∃t,Drains (y t) 0) ↔ v=key) :=
  Arrival.responds (b:=0) a.2.1 v

end Rule30.ForwardLoom.Rondo
