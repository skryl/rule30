import Rule30.TrackSpoolDecode

/-! A first zero is insufficient outside the restricted source
language. Explicit counterexamples grow forever after five and ten
turns respectively while the unmarked detector still fires. -/
namespace Rule30.TrackSpool.Lanes
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
set_option Elab.async false
set_option maxRecDepth 7000
set_option maxHeartbeats 1800000

def mixed : Word := [false,false,true,false,false,false,true]
def doubled : Word := [false,true,false,true,false,false,true,false,true,true,true]

theorem forever {w : Word} (n : Nat)
    (h : machine.state (true,decoded w) n=(true,pair)) :
    ¬Halts CTS.next CTS.halted (source w) := by
  change ¬Weave.Stops machine.compile (true,decoded w)
  rw [Track.shifted machine _ n,h]
  exact growing 0

theorem mixedLive : ¬Halts CTS.next CTS.halted (source mixed) :=
  forever 5 (by rfl)

theorem doubledLive : ¬Halts CTS.next CTS.halted (source (twins doubled)) :=
  forever 10 (by rfl)

theorem falseAlarm :
    signal.eventually (code.row mixed) ∧
    ¬Halts CTS.next CTS.halted (source mixed) ∧
    signal.eventually (code.row (twins doubled)) ∧
    ¬Halts CTS.next CTS.halted (source (twins doubled)) := by
  have h (w : Word) : signal.eventually (code.row (false::w)) :=
    ⟨_,(firstAlarm 0 w).1⟩
  exact ⟨h mixed.tail,mixedLive,h (twins doubled).tail,doubledLive⟩

end Rule30.TrackSpool.Lanes
