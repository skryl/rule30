import Rule30.DoubleRelayBobbinTrackPulseCountSweep

/-! Termination is the growing counter comparison, with no promise
on how often either input bit occurs. -/
namespace Rule30.DoubleRelay.Bobbin.Track.PulseGap.Count
open Slot (Pair)
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

def ends (w : List Pair) := Halts CTS.next CTS.halted (initial (input w))

theorem transfer {u v : Word} (g : Sweep u v) :
    Halts CTS.next CTS.halted (initial u) ↔ Halts CTS.next CTS.halted (initial v) := by
  have z : iterateSource CTS.next (initial u) u.length=initial v := g.result
  constructor
  · rintro ⟨n,h⟩
    have e := later h u.length
    rw [←Code.plus,Nat.add_comm,Code.plus,z] at e
    exact ⟨n,e⟩
  rintro ⟨n,h⟩
  exact ⟨u.length+n,by rw [Code.plus,z];exact h⟩

theorem accumulated (w : List Pair) :
    after (input w) ((input w).length+(queue w).length)=
      lift (Cross.first Cross.cancel (Cross.pair (hits w+1) 1)) := by
  rw [after,Code.plus]
  change iterateSource CTS.next (after (input w) (input w).length) _=_
  rw [(send w).result]
  exact (collect w).result.trans (packed w)

theorem test (w : List Pair) :
    ends w ↔ Cross.Stops Cross.cancel (Cross.pair (hits w+1) 1) := by
  rw [ends,transfer (send w),transfer (collect w),packed,simulated]
  rfl

theorem term (w : List Pair) : ends w ↔ (true,true)∈w := by
  rw [test,Cross.unequal,hits,←List.count_pos_iff]
  omega

theorem rounds (w : List Pair) (k : Nat) :
    after (input w) ((input w).length+(queue w).length+
        2*Cross.clock Cross.cancel (Cross.pair (hits w+1) 1) k)=
      lift (Cross.first Cross.cancel (Cross.state Cross.cancel (Cross.pair (hits w+1) 1) k)) := by
  rw [after,Code.plus]
  change iterateSource CTS.next (after (input w) (_+_)) _=_
  rw [accumulated,steps,Cross.reached]

end Rule30.DoubleRelay.Bobbin.Track.PulseGap.Count
