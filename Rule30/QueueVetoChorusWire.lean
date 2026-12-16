import Rule30.QueueVetoChorusRead

/-! Each public deadline and every compatible private appointment.
Before the public contact, even the western part of the new orbit
is identical across inputs, including the entire Vane history. -/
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

structure Wire (x : Row) (H t : Nat) (P : Prop) : Prop where
  slot : Slot H t
  port : Pin.Port (run x t) (place H t)
  active : run x t (place H t)=true ↔ P

variable {x y : Row} {d H t u : Nat} {P : Prop}

theorem identical (g : ReadyAt x d) (h : ReadyAt y d) (l : u<d)
    (i : Int) (k : i≤281) :
    run (install d x) u i=run (install d y) u i := by
  induction u generalizing i with
  | zero =>
    rw [run,run,install,install]
    split
    · rfl
    rw [g.start _ (by omega),h.start _ (by omega)]
  | succ u ih =>
    by_cases a : i=281
    · rw [a,read g (by omega),read h (by omega),g.before _ l,h.before _ l]
    rw [run,step,run,step,ih (by omega) _ (by omega),ih (by omega) _ (by omega),
      ih (by omega) _ (by omega)]

theorem Wire.input (g : Wire x H t P) : Input x (deadline H) P := by
  have f := g.slot.fits
  have h := f.ready g.port
  have left : ∀j≤2,x j=background 0 j := by
    have a : Base x 13 51 := f.exterior g.port (Nat.zero_le t)
    intro j l
    rw [a _ (by omega),background]
    exact same (by omega)
  cases b : run x t (place H t)
  · have s := Column.Heartbeat.forever h (Pin.shut f g.port b)
    refine ⟨⟨left,fun i _ => s i⟩,by unfold deadline;omega,Penta.Chorus.rise H,?_⟩
    rw [←g.active,b,(s _).trans (Penta.Chorus.rise H)]
    decide
  have r := Pin.trigger f g.port b
  rw [show t+2*(place H t).toNat-2=deadline H+1 by
    have a := g.slot.aligned
    have p := g.slot.fits.1
    omega] at r
  have a := Column.Heartbeat.clock h r
  exact ⟨⟨left,a.2.1⟩,a.1,a.2.2.1,iff_of_true a.2.2.2 (g.active.mp b)⟩

theorem Wire.captured (g : Wire x H t P) :
    run (install (deadline H) x) t (place H t+279)=true ↔ P := by
  have h := g.input.toReadyAt
  rw [rays h _ _ (by have a := g.slot.fits.1;omega),g.active]

theorem Wire.trace (g : Wire x H t P) (dense : Bool) (i : Nat) :
    test count dense (install (deadline H) x) (deadline H+i+lag) ↔
      P ∧ ∃k,i=2097152*k :=
  g.input.late dense i

end Rule30.QueueVeto.Chorus
