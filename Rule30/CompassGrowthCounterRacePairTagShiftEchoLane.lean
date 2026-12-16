import Rule30.CompassGrowthCounterRacePairTagShiftEchoTrace

/-!
Station k is empty until the front has crossed k delays.
At every used sample the raw value is identical at all three
stations. The same latch rule is used at each one.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
namespace Shift
namespace Echo
open Payload (span used Burst message offer)

abbrev packet := Payload.packet
abbrev closed := Payload.closed

def lanes (n m c : Nat) (b : Bool) (v : Stream) (k : Nat) :=
  Payload.lane (board n m c b v) (station n m c k)

variable {n m c k g t j : Nat} {b : Bool} {v : Stream}

theorem arrival (c k : Nat) : 11*(2*c*k)=delay c*k := by
  rw [←Nat.mul_assoc,delay,show 11*(2*c)=22*c by omega]

theorem burst (a : ready n m c b v) (l : k≤2) :
    Burst (lanes n m c b v k) m v (2*c*k) := by
  constructor
  · intro t h
    rw [arrival] at h
    exact Payload.outside (blank a.1 b v) t _ (by unfold station;omega)
  intro t h e
  rw [lanes,Payload.lane,arrival,a.2 _ l t h e,board,Payload.loaded _ _ _ h,
    Payload.strip,decide_eq_true e,if_pos rfl]

theorem raw (a : ready n m c b v) (l : k≤2) (h : j≤m) :
    run (board n m c b v) (delay c*k+(22*j+1)) (station n m c k)=v j := by
  rw [a.2 _ l _ (by unfold span;omega) (by unfold used;omega),board,
    Payload.loaded _ _ _ (by unfold span;omega),Payload.strip,
    decide_eq_true (by unfold used;omega),if_pos rfl,message,if_neg (by omega),
    if_pos (by omega),show (22*j+1)/22=j by omega]

theorem packet_zero (a : ready n m c b v) (g : Nat) :
    packet (lanes n m c b v 0) g=offer m v 0 g := by
  rw [packet,(burst a (k:=0) (by decide)).packets,Nat.mul_zero]

theorem packet_one (a : ready n m c b v) (g : Nat) :
    packet (lanes n m c b v 1) g=offer m v (2*c) g := by
  rw [packet,(burst a (k:=1) (by decide)).packets,Nat.mul_one]

theorem packet_two (a : ready n m c b v) (g : Nat) :
    packet (lanes n m c b v 2) g=offer m v (4*c) g := by
  rw [packet,(burst a (k:=2) (by decide)).packets,show 2*c*2=4*c by omega]

theorem closed_one (a : ready n m c b v) (g : Nat) :
    closed (lanes n m c b v 1) g=decide (2*c+2*m<g) := by
  rw [closed,(burst a (k:=1) (by decide)).seal,Nat.mul_one]

end Echo

end Shift

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
