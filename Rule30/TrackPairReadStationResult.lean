import Rule30.TrackPairReadStationRead

/-! Recurrence on a single orbit. The compared pair is always (0,1).
These results include a reference clock, generated using the table. -/
namespace Rule30.TrackPairRead.Station
open Rotor.Front.Pair.Compass
open Pulse (Word)
set_option Elab.async false

theorem tail (p : CTS.Program) (w : Word) (cut : Nat) :
    (∃t,cut<t ∧ alarm p ((code p).row w) t=true) ↔
      Halts CTS.next CTS.halted (CTS.initial p w) := by
  rw [←result]
  constructor
  · rintro ⟨t,_,g⟩
    have ht := (Bool.and_eq_true _ _).mp g |>.1
    have endTime : t+1=64*start p (epoch p t) := of_decide_eq_true ht
    have e : t=last p (epoch p t) := by unfold last;omega
    exact ⟨_,(success p w (epoch p t)).mp ((congrArg (alarm p ((code p).row w)) e).symm.trans g)⟩
  rintro ⟨h,g⟩
  let z := List.replicate (cut+1) false ++ true::h
  let e := Serial.mark z-1
  have a := (Serial.markSize z).1
  have b : z.length<2^z.length := Nat.lt_two_pow_self
  have l : cut<z.length := by simp [z];omega
  have o := openAt p e
  have y : cut<last p e := by unfold last;unfold e at *;omega
  refine ⟨_,y,(success p w e).mpr ?_⟩
  rw [show label e=z from allWords z,show Serial.proposal z=h from Serial.returns h _]
  exact g

open DoubleRelay.Bobbin.Track

theorem cm2 (p : Two.CM.Table) (c : Two.CM.State) (cut : Nat) :
    let x := (code Fixed.source).row (Fixed.input (Two.CM.program p) (Two.CM.start p c))
    (∃t,cut<t ∧ alarm Fixed.source x t=true) ↔ Two.CM.Terminates p c :=
  (tail Fixed.source _ cut).trans ((Fixed.correct (Two.CM.program p) (Two.CM.start p c)).trans
    ((Two.CM.correct p c).trans (Two.CM.partialRun p c)))

theorem twinCM (p : Two.CM.Table) (c : Two.CM.State) (cut : Nat) :
    let x := (code Twin.Fixed.program).row
      (Twin.Fixed.seed (Two.CM.program p) (Two.CM.start p c))
    (∃t,cut<t ∧ alarm Twin.Fixed.program x t=true) ↔ Two.CM.Terminates p c :=
  (tail Twin.Fixed.program _ cut).trans
    ((Twin.Fixed.correct (Two.CM.program p) (Two.CM.start p c)).trans
      ((Two.CM.correct p c).trans (Two.CM.partialRun p c)))

end Rule30.TrackPairRead.Station
