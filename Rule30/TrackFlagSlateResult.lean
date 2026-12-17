import Rule30.TrackFlagSlateTiming

/-! Universal halt reports with an address using just the strobe
period and the ordinary tick. All rule checks run in the finite
receiver. Neither the source table nor any appendant data are
arguments of the address or the raw packet generator. -/
namespace Rule30.TrackFlag.Walk.Feed
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Glide (P Starts firstRule)
open DoubleRelay.Bobbin.Track
set_option Elab.async false
set_option maxHeartbeats 2000000

theorem universal (q : Nat) (p : CTS.Program) (h : P p=q) :
    address q=path p := by rw [←h,addressCorrect]

theorem tail {p : CTS.Program} (a : Starts p) (w : Word) (cut : Nat) :
    (∃t,cut<t ∧ hit p (input (P p) ((Queue.code p).row w)) t=true) ↔
      Halts CTS.next CTS.halted (CTS.initial p w) := by
  constructor
  · rintro ⟨t,_,h⟩
    obtain ⟨e,_,g⟩ := (atTick a w t).mp h
    exact Slate.noFalse g
  intro g
  obtain ⟨e,l,h⟩ := (Slate.result p (P p) w cut).mpr g
  have u := window p e
  have y := spacious p e
  exact ⟨finish p e+2,by unfold finish;omega,(atTick a w _).mpr ⟨e,rfl,h⟩⟩

theorem cm2 (p : Two.CM.Table) (s : Two.CM.State) (cut : Nat) :
    let x := Fixed.encoding.row (Fixed.input (Two.CM.program p) (Two.CM.start p s))
    (∃t,cut<t ∧ hit Fixed.source (input (P Fixed.source) x) t=true) ↔ Two.CM.Terminates p s :=
  (tail (firstRule Fixed.P) _ cut).trans
    ((Fixed.correct (Two.CM.program p) (Two.CM.start p s)).trans
      ((Two.CM.correct p s).trans (Two.CM.partialRun p s)))

theorem twinCM (p : Two.CM.Table) (s : Two.CM.State) (cut : Nat) :
    let x := Twin.Fixed.row (Two.CM.program p) (Two.CM.start p s)
    (∃t,cut<t ∧ hit Twin.Fixed.program (input (P Twin.Fixed.program) x) t=true) ↔
      Two.CM.Terminates p s :=
  (tail (firstRule Twin.Fixed.P) _ cut).trans
    ((Twin.Fixed.correct (Two.CM.program p) (Two.CM.start p s)).trans
      ((Two.CM.correct p s).trans (Two.CM.partialRun p s)))

end Rule30.TrackFlag.Walk.Feed
