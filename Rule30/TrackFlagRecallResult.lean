import Rule30.TrackFlagRecallArchive

/-! Sparse listening on the two complete interpreters. Both r and
t are absolute ticks. No sample before r enters any answer. -/
namespace Rule30.TrackPairRead.Recall
open Rotor.Front.Pair.Compass
open Pulse (Word)
open TrackFlag.Glide (firstRule)
open TrackFlag.Slate.Shift (strobe)
open DoubleRelay.Bobbin.Track
open Solo (stamp input)
open Fresh (fromTick)
set_option Elab.async false
set_option maxHeartbeats 1600000

theorem cm2 (p : Two.CM.Table) (s : Two.CM.State) (r cut : Nat) :
    let x := Fixed.encoding.row (Fixed.input (Two.CM.program p) (Two.CM.start p s))
    (∃t,cut<t ∧ listen Fixed.source (fromTick (input (strobe Fixed.source) x) r) r t=true) ↔
      Two.CM.Terminates p s :=
  (tail (stamp (firstRule Fixed.P)) _ r cut).trans
    ((Fixed.correct (Two.CM.program p) (Two.CM.start p s)).trans
      ((Two.CM.correct p s).trans (Two.CM.partialRun p s)))

theorem twinCM (p : Two.CM.Table) (s : Two.CM.State) (r cut : Nat) :
    let x := Twin.Fixed.row (Two.CM.program p) (Two.CM.start p s)
    (∃t,cut<t ∧ listen Twin.Fixed.program (fromTick (input (strobe Twin.Fixed.program) x) r) r t=true) ↔
      Two.CM.Terminates p s :=
  (tail (stamp (firstRule Twin.Fixed.P)) _ r cut).trans
    ((Twin.Fixed.correct (Two.CM.program p) (Two.CM.start p s)).trans
      ((Two.CM.correct p s).trans (Two.CM.partialRun p s)))

end Rule30.TrackPairRead.Recall
