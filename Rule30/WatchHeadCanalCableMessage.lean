import Rule30.WatchHeadCanalCableReceive

/-! The frame origin is in cable coordinates. The clock reference,
launch rank and candidate head are independent of the receiving
station and the transit distance. -/
namespace Rule30.Cable
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open Ruler (frame)

structure Message where
  ref : Clock
  address : Nat
  entry : Nat
  age : Nat
  order : Nat
  power : ref.P=2^order
  live : 0<ref.P*age
  phase : 4∣ref.P*age

namespace Message
variable (q : Message)

def duration := q.ref.P*q.age
def origin : Int := 1-2*↑q.duration
def displacement := q.ref.tap (q.address+1)-q.origin
def source : Row := fun i => q.ref.row q.entry (i+q.displacement)
def packet := emit q.source q.duration
def pulse := q.ref.row (q.entry+q.age) (q.ref.tap (q.address+1))

theorem ready : joins q.packet q.duration := (joined _ q.live).1

theorem east (i : Int) (h : q.origin≤i) : q.packet i=q.source i := upper _ q.live _ h

theorem west (i : Int) (h : i≤ -↑(28*q.duration:Nat)) : q.packet i=cold i :=
  before q.ready i h

theorem contact : run q.packet q.duration (port q.duration)=q.pulse := by
  have h := translated (q.ref.row q.entry) (-q.displacement) q.duration (port q.duration)
  rw [show translate (q.ref.row q.entry) (-q.displacement)=q.source by
      funext i;rw [translate,source,Int.sub_neg],
    show port q.duration- -q.displacement=q.ref.tap (q.address+1)+↑q.duration by
      unfold port displacement origin;omega] at h
  rw [packet,←show Carrier.ray (emit q.source q.duration) q.duration 1=
    run (emit q.source q.duration) q.duration (port q.duration) from rfl,
    direct _ (show 0<q.duration from q.live),h,pulse,Clock.add]
  rfl

theorem sustained (t : Nat) (e : q.duration≤t) :
    (run q.packet t (port t) ^^ Carrier.ray cold t 1)=q.pulse := by
  have a := crossing q.ready (t-q.duration)
  rw [Nat.add_sub_of_le e,normal (show 4∣q.duration from q.phase),quiet,Bool.xor_false] at a
  exact a.trans q.contact

theorem preserved (t : Nat) (e : q.duration≤t) (a : 4∣t) :
    run q.packet t (port t)=q.pulse := (deliver q.ready q.phase a e).trans q.contact

end Message
end Rule30.Cable
