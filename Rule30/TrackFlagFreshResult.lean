import Rule30.TrackFlagFreshBound

/-! Begin at any ordinary tick, with an empty receiver and no
prefix of the trace. There are no reports on divergent sources.
Every terminating source gives arbitrarily late reports. -/
namespace Rule30.TrackPairRead.Fresh
open Rotor.Front.Pair.Compass
open Pulse (Word)
open TrackFlag.Glide (firstRule)
open TrackFlag.Slate.Shift (strobe)
open DoubleRelay.Bobbin.Track
open Solo (Stamp stamp input)
set_option Elab.async false
set_option maxHeartbeats 1800000

variable {A : Type}

theorem tail {p : CTS.Program} (c : Engine p A) (a : Stamp p) (w : Word) (r cut : Nat) :
    (∃t,cut<t ∧ hit c (fromTick (input (strobe p) ((Queue.code p).row w)) r) t=true) ↔
      Halts CTS.next CTS.halted (CTS.initial p w) := by
  constructor
  · rintro ⟨t,l,h⟩
    exact (Solo.tail a w cut).mp ⟨r+t,by omega,noExtra c a w r t h⟩
  intro h
  obtain ⟨j,g⟩ := synchronized c a w r
  obtain ⟨t,l,d⟩ := (Solo.tail a w (r+cut+j)).mpr h
  refine ⟨t-r,by omega,?_⟩
  rw [g _ (by omega),Nat.add_sub_of_le (by omega : r≤t)]
  exact d

theorem terminates {p : CTS.Program} (c : Engine p A) (a : Stamp p) (w : Word) (r : Nat) :
    (∃t,hit c (fromTick (input (strobe p) ((Queue.code p).row w)) r) t=true) ↔
      Halts CTS.next CTS.halted (CTS.initial p w) := by
  constructor
  · rintro ⟨t,h⟩
    obtain ⟨_,_,d⟩ := (atTick c a w r t).mp h
    exact TrackFlag.Slate.noFalse (sound c d)
  intro h
  obtain ⟨t,_,d⟩ := (tail c a w r 0).mpr h
  exact ⟨t,d⟩

theorem cm2 (c : Engine Fixed.source A) (p : Two.CM.Table) (s : Two.CM.State) (r cut : Nat) :
    let x := Fixed.encoding.row (Fixed.input (Two.CM.program p) (Two.CM.start p s))
    (∃t,cut<t ∧ hit c (fromTick (input (strobe Fixed.source) x) r) t=true) ↔
      Two.CM.Terminates p s :=
  (tail c (stamp (firstRule Fixed.P)) _ r cut).trans
    ((Fixed.correct (Two.CM.program p) (Two.CM.start p s)).trans
      ((Two.CM.correct p s).trans (Two.CM.partialRun p s)))

theorem twinCM (c : Engine Twin.Fixed.program A)
    (p : Two.CM.Table) (s : Two.CM.State) (r cut : Nat) :
    let x := Twin.Fixed.row (Two.CM.program p) (Two.CM.start p s)
    (∃t,cut<t ∧ hit c (fromTick (input (strobe Twin.Fixed.program) x) r) t=true) ↔
      Two.CM.Terminates p s :=
  (tail c (stamp (firstRule Twin.Fixed.P)) _ r cut).trans
    ((Twin.Fixed.correct (Two.CM.program p) (Two.CM.start p s)).trans
      ((Two.CM.correct p s).trans (Two.CM.partialRun p s)))

end Rule30.TrackPairRead.Fresh
