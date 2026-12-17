import Rule30.TrackFlagSoloBound

/-! Every-tick detection for both full eight-phase compilers, using
one cell, a fixed finite reader, and a one-way address taking just
the strobe exponent and the tick. -/
namespace Rule30.TrackPairRead.Solo
open Rotor.Front.Pair.Compass
open Pulse (Word)
open TrackFlag.Glide (firstRule)
open TrackFlag.Walk (spacious)
open TrackFlag.Slate.Shift (strobe)
open DoubleRelay.Bobbin.Track
set_option Elab.async false
set_option maxHeartbeats 1700000

theorem tail {p : CTS.Program} (a : Stamp p) (w : Word) (cut : Nat) :
    (∃t,cut<t ∧ hit p (input (strobe p) ((Queue.code p).row w)) t=true) ↔
      Halts CTS.next CTS.halted (CTS.initial p w) := by
  constructor
  · rintro ⟨t,_,h⟩
    obtain ⟨e,_,g⟩ := (atTick a w t).mp h
    exact TrackFlag.Slate.noFalse g
  intro g
  obtain ⟨e,l,h⟩ := (TrackFlag.Slate.result p (TrackFlag.Glide.P p) w cut).mpr g
  have u := room p e
  have y := spacious p e
  exact ⟨finish p e+6,by unfold finish;omega,(atTick a w _).mpr ⟨e,rfl,h⟩⟩

theorem cm2 (p : Two.CM.Table) (s : Two.CM.State) (cut : Nat) :
    let x := Fixed.encoding.row (Fixed.input (Two.CM.program p) (Two.CM.start p s))
    (∃t,cut<t ∧ hit Fixed.source (input (strobe Fixed.source) x) t=true) ↔
      Two.CM.Terminates p s :=
  (tail (stamp (firstRule Fixed.P)) _ cut).trans
    ((Fixed.correct (Two.CM.program p) (Two.CM.start p s)).trans
      ((Two.CM.correct p s).trans (Two.CM.partialRun p s)))

theorem twinCM (p : Two.CM.Table) (s : Two.CM.State) (cut : Nat) :
    let x := Twin.Fixed.row (Two.CM.program p) (Two.CM.start p s)
    (∃t,cut<t ∧ hit Twin.Fixed.program (input (strobe Twin.Fixed.program) x) t=true) ↔
      Two.CM.Terminates p s :=
  (tail (stamp (firstRule Twin.Fixed.P)) _ cut).trans
    ((Twin.Fixed.correct (Two.CM.program p) (Two.CM.start p s)).trans
      ((Two.CM.correct p s).trans (Two.CM.partialRun p s)))

end Rule30.TrackPairRead.Solo
