import Rule30.WatchHeadCanalCableMessage

/-! The SparseTag emitter needs the incoming raw Queue and
the appointment computed from its neutral frames and length.
No receiver tape or receiver distance enters the packet. -/
namespace Rule30.SparseTag.Tide
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Rotor.Front.Pair.Compass.Queue.Flare
open Focus.Path (seed)
open Cable (Message)

variable (xs : Bits) (n : Nat) (b : Bool)

theorem alignedTime : 4∣time xs n := by
  rw [time,period]
  exact Nat.dvd_trans (Nat.pow_dvd_pow 2 (by decide : 2≤28)) (Nat.dvd_mul_right _ _)

def message (e : Nat) : Message where
  ref := basis xs.length n
  entry := e
  age := age xs n
  order := 28
  power := period
  live := (window xs n).1
  phase := alignedTime xs n
  address := address xs.length n

def sender := message xs n (entry xs n b)

theorem distant (N : Nat) : 64*Duel.budget N≤(Sluice.station (height N)).ticks := by
  rw [Duel.budget,Couple.maximum,Sluice.deadline,Sluice.scale,
    show Couple.period target=(seed program).P from rfl,period,show 64=2^6 from rfl,
    ←Nat.mul_assoc,←Nat.pow_add,←Nat.pow_add,show target.width=7 from rfl]
  exact Nat.pow_le_pow_right (by decide) (by unfold height;omega)

theorem clearance : 64*time xs n≤(Sluice.station (height (size xs.length n))).ticks :=
  Nat.le_trans (Nat.mul_le_mul_left 64 (bound xs n)) (distant _)

theorem payloadBit : (sender xs n b).pulse=b := phase xs n b

theorem exposed :
    let q := sender xs n b
    run q.packet (time xs n) (Cable.port (time xs n))=b :=
  (sender xs n b).contact.trans (payloadBit xs n b)

theorem carried (t : Nat) (e : time xs n≤t) :
    (run (sender xs n b).packet t (Cable.port t) ^^ Carrier.ray Cable.cold t 1)=b :=
  ((sender xs n b).sustained t e).trans (payloadBit xs n b)

theorem messageEast (e : Nat) (i : Int) (h : radius-(message xs n e).displacement≤i) :
    (message xs n e).packet i=false := by
  have g : (basis xs.length n).tap (address xs.length n+1)≤(basis xs.length n).d :=
    by unfold Rotor.Front.Pair.Compass.Queue.Fast.Clock.tap;omega
  have l := (enough xs n).1
  rw [(message xs n e).east i (by
    change radius-((basis xs.length n).tap (address xs.length n+1)-(message xs n e).origin)≤i at h
    omega)]
  exact Focus.blank _ radius (enough xs n) _ _ (by omega)

end Rule30.SparseTag.Tide
