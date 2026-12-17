import Rule30.TrackLyricWestProbeResult

/-! The complete rolling stationary interface for both eight-phase
compilers. A prefix initializes only N. No samples from the interval
between the prefix and the first live window can affect the answer. -/
namespace Rule30.TrackLyric.West.Probe.Roll
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track
set_option Elab.async false
set_option maxHeartbeats 1300000
set_option maxRecDepth 1400

theorem fixed (p : Two.CM.Table) (s : Two.CM.State) :
    let w := Fixed.input (Two.CM.program p) (Two.CM.start p s)
    accepts Fixed.source (Fixed.encoding.row w) ↔ Two.CM.Terminates p s :=
  (universal Fixed.P _
    (Clock.firstBit (Weave.Counter.Small.symbols Universal.size)
      (Weave.Counter.Small.machine Universal.program)
      (Weave.Counter.Small.input
        (Fixed.start (Universal.number (Two.CM.program p) (Two.CM.start p s)))))).trans
    ((Fixed.correct (Two.CM.program p) (Two.CM.start p s)).trans
      ((Two.CM.correct p s).trans (Two.CM.partialRun p s)))

theorem twin (p : Two.CM.Table) (s : Two.CM.State) :
    let x := Twin.Fixed.row (Two.CM.program p) (Two.CM.start p s)
    accepts Twin.Fixed.program x ↔ Two.CM.Terminates p s :=
  (universal Twin.Fixed.P _
    (Clock.firstBit (Twin.symbols Universal.size) (Twin.controller Universal.program)
      (Twin.compact (Universal.initial (Two.CM.program p) (Two.CM.start p s))))).trans
    ((Twin.Fixed.correct (Two.CM.program p) (Two.CM.start p s)).trans
      ((Two.CM.correct p s).trans (Two.CM.partialRun p s)))

variable {p : CTS.Program} {N s i : Nat} {f g : Nat → Pair}

theorem unchanged (e : ∀j,s-radius p N≤j → f j=g j) (i : Nat) :
    walker p f s N i=walker p g s N i := by
  induction i with
  | zero =>
    have b : back p f s N=back p g s N := by
      funext d
      rw [back,back]
      split
      · exact e _ (by omega)
      rfl
    rw [walker,walker,full,full,b]
  | succ i ih =>
    rw [walker,walker,ih,e (s+i+1) (by omega)]

theorem ignores (a : found p f N)
    (u : ∀j,j<Station.deadline p N → (f j).1=(g j).1)
    (e : ∀j,Clock.boot p N-radius p (N+12)≤j → f j=g j) :
    found p g N ∧ ∀j,pulse p f (Clock.boot p N) (N+12) j ↔ pulse p g (Clock.boot p N) (N+12) j := by
  refine ⟨(causal u).mp a,fun j => ?_⟩
  rw [pulse,pulse,unchanged e j,unchanged e (j+1)]

end Rule30.TrackLyric.West.Probe.Roll
