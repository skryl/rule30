import Rule30.TrackPairReadTrial
import Rule30.DoubleRelayBobbinTrackTwinSource
import Rule30.TwoCM

/-! Both universal eight-rule sources with the same input-independent
two-photo protocol. No assumption that an observation date happens
to coincide with a command. The trials still use an external schedule
and unbounded observation width. -/
namespace Rule30.TrackPairRead
open Rotor.Front.Pair.Compass
open DoubleRelay.Bobbin.Track
set_option Elab.async false
set_option maxHeartbeats 1200000

variable {m : Nat} (M : Fin m → Two.Instr (Fin m)) (s : Two.Config (Fin m))

theorem fixed :
    (∃h,trial Fixed.source (Fixed.encoding.row (Fixed.input M s)) h) ↔
      Halts (Two.step M) (Two.stopped M) s :=
  (result Fixed.source (Fixed.input M s)).trans (Fixed.correct M s)

theorem twin :
    (∃h,trial Twin.Fixed.program (Twin.Fixed.row M s) h) ↔
      Halts (Two.step M) (Two.stopped M) s :=
  (result Twin.Fixed.program (Twin.Fixed.seed M s)).trans (Twin.Fixed.correct M s)

theorem cm2 (p : Two.CM.Table) (c : Two.CM.State) :
    let X := Fixed.encoding.row (Fixed.input (Two.CM.program p) (Two.CM.start p c))
    (∃h,trial Fixed.source X h) ↔ Two.CM.Terminates p c :=
  (fixed (Two.CM.program p) (Two.CM.start p c)).trans
    ((Two.CM.correct p c).trans (Two.CM.partialRun p c))

theorem twinCM (p : Two.CM.Table) (c : Two.CM.State) :
    let X := Twin.Fixed.row (Two.CM.program p) (Two.CM.start p c)
    (∃h,trial Twin.Fixed.program X h) ↔ Two.CM.Terminates p c :=
  (twin (Two.CM.program p) (Two.CM.start p c)).trans
    ((Two.CM.correct p c).trans (Two.CM.partialRun p c))

end Rule30.TrackPairRead
