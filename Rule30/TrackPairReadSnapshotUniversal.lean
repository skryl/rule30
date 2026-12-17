import Rule30.TrackPairReadSnapshotModes

/-! All three snapshot choices use only a single current row. The
budget can grow arbitrarily slowly, and every halt has arbitrarily
late reports. Fixed and twin share the same observation algorithms. -/
namespace Rule30.TrackPairRead.Snapshot
open Rotor.Front.Pair.Compass
open Pulse (Word)
open TrackFlag.Walk (plan valid wins date)
open DoubleRelay.Bobbin.Track
set_option Elab.async false
set_option maxHeartbeats 1600000

def seen (mode : Mode) (p : CTS.Program) (x : Row) (cap : Nat → Nat) (t : Nat) :=
  detect mode p (cap t) t (run x t)

theorem complete (mode : Mode) (p : CTS.Program) (w : Word) {cap : Nat → Nat}
    (g : grows cap) (cut : Nat) :
    (∃t,cut<t ∧ seen mode p ((Queue.code p).row w) cap t=true) ↔
      Halts CTS.next CTS.halted (CTS.initial p w) := by
  rw [←stopWord]
  constructor
  · rintro ⟨t,_,h⟩
    obtain ⟨e,_,_,b,_⟩ := (atRow ..).mp h
    exact ⟨plan p e,b⟩
  rintro ⟨h,b⟩
  change h=w++written p h at b
  have z := congrArg List.length b
  rw [List.length_append] at z
  obtain ⟨n,u⟩ := g (cost mode p w.length)
  obtain ⟨e,l,a,y⟩ := TrackFlag.Walk.late p h (cut+n) (by omega)
  exact ⟨date p e,by omega,(atRow ..).mpr ⟨e,rfl,a,by rw [wins,y];exact b,u _ (by omega)⟩⟩

theorem fixedReader (mode : Mode) (p : Two.CM.Table) (s : Two.CM.State) {cap : Nat → Nat}
    (g : grows cap) (cut : Nat) :
    let x := Fixed.encoding.row (Fixed.input (Two.CM.program p) (Two.CM.start p s))
    (∃t,cut<t ∧ seen mode Fixed.source x cap t=true) ↔ Two.CM.Terminates p s :=
  (complete mode _ _ g cut).trans
    ((Fixed.correct (Two.CM.program p) (Two.CM.start p s)).trans
      ((Two.CM.correct p s).trans (Two.CM.partialRun p s)))

theorem twinReader (mode : Mode) (p : Two.CM.Table) (s : Two.CM.State) {cap : Nat → Nat}
    (g : grows cap) (cut : Nat) :
    let x := Twin.Fixed.row (Two.CM.program p) (Two.CM.start p s)
    (∃t,cut<t ∧ seen mode Twin.Fixed.program x cap t=true) ↔ Two.CM.Terminates p s :=
  (complete mode _ _ g cut).trans
    ((Twin.Fixed.correct (Two.CM.program p) (Two.CM.start p s)).trans
      ((Two.CM.correct p s).trans (Two.CM.partialRun p s)))

end Rule30.TrackPairRead.Snapshot
