import Rule30.DoubleRelayBobbinTrackHeddleHarvestData

/-! Every physical sample through the end of the second generated
sweep agrees with the head of the ordinary tag system, including
its zeros. The same high samples mark the full set of contacts. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Heddle.Harvest
open Packet
set_option Elab.async false
set_option maxHeartbeats 2000000

def date (k : Nat) := 23+11*k

variable (east : Row) (a b : Bool)

private theorem digits :
    ∀a b : Bool,∀k : Fin 11,4+k.val<CTS.horizon (start a b) 3 →
    (state a b (4+k.val)).tape.head?=some (bit (Settle.rounds (payload a b) (2+k.val))) ∧
    (state a b (4+k.val)).tape.head?=(first a b ++ second a b)[k.val]? := by
  decide +kernel

theorem sweeps (k : Nat) (l : 4+k<CTS.horizon (start a b) 3) :
    (state a b (4+k)).tape.head?=some (run (board east a b) (date k) 5) ∧
    (state a b (4+k)).tape.head?=(first a b ++ second a b)[k]? := by
  have p := passes a b
  have f := digits a b ⟨k,by omega⟩ l
  rw [show date k=11*(2+k)+1 by unfold date;omega,
    sample (held ..) (Settle.launched ..).2 _ (by omega)]
  exact f

theorem detect (k : Nat) (l : 4+k<CTS.horizon (start a b) 3) :
    Pace.signal (board east a b) (date k+2) ↔
    (state a b (4+k)).tape.head?=some true := by
  rw [(sweeps east a b k l).1,show date k=11*(2+k)+1 by unfold date;omega,
    show 11*(2+k)+1+2=11*(2+k)+3 by omega,contact (held ..)]
  simp

/-- No spurious contact on any intermediate tick. -/
theorem throughout (t : Nat)
    (lo : 25≤t) (hi : t<date ((first a b).length+(second a b).length)+2) :
    Pace.signal (board east a b) t ↔
      ∃k,t=date k+2 ∧ (state a b (4+k)).tape.head?=some true := by
  have g := passes a b
  unfold date at hi
  constructor
  · intro d
    have e := ((Pace.report (held ..) t).mp d).1
    let k := t/11-2
    have a0 : t=date k+2 := by unfold date k;omega
    exact ⟨k,a0,(detect east a b k (by unfold k;omega)).mp (a0 ▸ d)⟩
  rintro ⟨k,rfl,h⟩
  apply (detect east a b k ?_).mpr h
  unfold date at hi
  omega

end Rule30.DoubleRelay.Bobbin.Track.Heddle.Harvest
