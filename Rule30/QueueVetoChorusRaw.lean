import Rule30.QueueVetoChorusWire

/-! A diagnostic at the moving Penta ray itself, before its long
transit through Flare. The intervened future equals the future of a
second auxiliary row. The actual computation never uses that row. -/
namespace Rule30.QueueVeto.Chorus
open Rotor.Front.Pair.Compass.Queue.Flare
open HiddenTile.Ivy.Fifo (Word line)
open TrackChime
open DoubleRelay.Bobbin.Track (Quiet.Beam)
open TagRelay TagRelay.Apex
open HiddenTile.Fir (view)
open HiddenTile.Holly.Home.Sixteen (Ready)
open Quick.Seven.Library.Steer.Back (forward predecessor repair restore)
open Beacon.Long (test count)
set_option Elab.async false
set_option maxRecDepth 6000
set_option maxHeartbeats 1700000
open Penta.Chorus (Slot place deadline)

variable {x : Row} {H t : Nat} {P : Prop}

def counter (x : Row) (H t : Nat) :=
  repair x t (place H t) (DoubleRelay.Bobbin.Track.Quiet.Beam.veto x t (place H t))

theorem auxiliary (x : Row) (H t : Nat) :
    run (counter x H t) t=DoubleRelay.Bobbin.Track.Quiet.Beam.veto x t (place H t) := by
  apply (restore (x:=x) (t:=t) (r:=place H t)
    (y:=DoubleRelay.Bobbin.Track.Quiet.Beam.veto x t (place H t)) _).1
  intro j l
  rw [DoubleRelay.Bobbin.Track.Quiet.Beam.veto,if_neg (by omega)]

theorem Wire.opposite (g : Wire x H t P) : Wire (counter x H t) H t (¬P) := by
  refine ⟨g.slot,?_,?_⟩
  · rw [auxiliary]
    exact Pin.change g.port
  rw [auxiliary,DoubleRelay.Bobbin.Track.Quiet.Beam.veto,if_pos rfl,←g.active]
  simp

def intervened (x : Row) (H t : Nat) :=
  DoubleRelay.Bobbin.Track.Quiet.Beam.veto (install (deadline H) x) t (place H t+279)

theorem Wire.coupled (g : Wire x H t P) :
    intervened x H t=run (install (deadline H) (counter x H t)) t := by
  have h := g.input.toReadyAt
  have k := g.opposite.input.toReadyAt
  funext i
  by_cases b : i≤281
  · have l : t<deadline H := by have := g.slot.range;unfold deadline;omega
    rw [intervened,DoubleRelay.Bobbin.Track.Quiet.Beam.veto,
      if_neg (by have := g.slot.fits.1;omega)]
    exact identical h k l i b
  obtain ⟨j,rfl⟩ : ∃j : Int,i=j+279 := ⟨i-279,by omega⟩
  have a : 2-↑(deadline H)+↑t≤j := by have := g.slot.range;unfold deadline;omega
  rw [intervened,DoubleRelay.Bobbin.Track.Quiet.Beam.veto,rays h _ _ a,
    rays k _ _ a,auxiliary,DoubleRelay.Bobbin.Track.Quiet.Beam.veto]
  simp only [show j+279=place H t+279 ↔ j=place H t by omega]

theorem Wire.reversed (g : Wire x H t P) (dense : Bool) (i : Nat) :
    test count dense (intervened x H t) (deadline H-t+i+lag) ↔
      ¬P ∧ ∃k,i=2097152*k := by
  rw [g.coupled,←Beacon.Long.shift,
    show t+(deadline H-t+i+lag)=deadline H+i+lag by
      have := g.slot.range;unfold deadline;omega]
  exact g.opposite.trace dense i

theorem Wire.rawVeto (g : Wire x H t P) (dense : Bool) :
    reports (intervened x H t) dense ↔ ¬P := by
  rw [g.coupled]
  have c := g.opposite.input
  have l : t+11≤deadline H := by have := g.slot.range;unfold deadline;omega
  have q (y : Row) (u : Nat) : matchAt (run y t) dense u ↔ matchAt y dense (t+u) := by
    rw [matchAt,matchAt,←run_add,←run_add,←Beacon.Long.shift]
    simp only [Nat.add_assoc]
  constructor
  · rintro ⟨u,h⟩
    exact (c.correct dense).mp ⟨_,(q _ _).mp h⟩
  intro p
  refine ⟨deadline H-11-t,(q _ _).mpr ?_⟩
  rw [Nat.add_sub_of_le (by omega)]
  exact (c.initial dense).mpr p

end Rule30.QueueVeto.Chorus
