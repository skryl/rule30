import Rule30.TrackChimeCrankClock

namespace Rule30.TrackChime.Crank
open Rule30.DoubleRelay.Bobbin.Track hiding frame
open Rule30.DoubleRelay.Bobbin
open Rule30.HiddenTile.Ivy.Fifo (Word)
open Rule30.Quick.Seven.Library
open Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 1024
set_option maxRecDepth 6000

/-! The external walking observer on a mounted row. -/

open Rotor.Front.Pair.Compass.Queue
open ForwardLoom.Spur
open Walker (Hands)
open TrackTriplet (stream)

variable {U u : Word} {H : Prop} (a : Mount U u)

def Mount.date (i : Nat) (v : Hands) :=
  (TrackUniform.gate U u).P * (TrackTriplet.first u+v.elapsed+skip (3*i) false+
    Cycle.pause a.device (3*i))

def Mount.look (i : Nat) (v : Hands) :=
  let t := a.date i v
  run a.x t (a.device.tap (3*i+1)+↑t)

def Mount.schedule : Nat → Hands
  | 0 => ⟨0,3*(TrackTriplet.init u).length⟩
  | i+1 =>
    let v := schedule i
    Walker.advance (Latch.table U) i v (a.look i v)

def Mount.tick (i : Nat) := a.date i (a.schedule i)
def Mount.site (i : Nat) := a.device.tap (3*i+1)+↑(a.tick i)
def Mount.bit (i : Nat) := run a.x (a.tick i) (a.site i)

theorem Mount.capture (g : Latch.Emitter U u H) (i : Nat) :
    a.look i (TrackTriplet.arm U u i)=stream U u i := by
  have f : TrackTriplet.first u+(TrackTriplet.arm U u i).elapsed=
      launch (3*i) (TrackTriplet.rest U u i) :=
    (Walker.follows (Latch.table U) (TrackTriplet.init u) i (g.ongoing i)).1
  rw [Mount.look,Mount.date,f]
  have e := Cycle.unmask a.device (3*i) (TrackTriplet.rest U u i)
  rw [Fast.Clock.row,Ruler.frame,show a.device.x=a.x from rfl,
    show a.device.P=(TrackUniform.gate U u).P from rfl] at e
  exact e

theorem Mount.follows (g : Latch.Emitter U u H) (i : Nat) :
    a.schedule i=TrackTriplet.arm U u i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Mount.schedule]
    rw [ih,a.capture g,←TrackTriplet.valid g]
    rfl

theorem Mount.read (g : Latch.Emitter U u H) (i : Nat) :
    a.bit i=true ↔ High (Latch.initial U u) i := by
  change a.look i (a.schedule i)=true ↔ _
  rw [a.follows g,a.capture g,TrackTriplet.high]

theorem Mount.answer (g : Latch.Emitter U u H) :
    (∃i,a.bit i=true ∧ a.bit (i+10)=true ∧ a.bit (i+20)=true) ↔ H := by
  simp only [a.read g,←g.explicit,Triple]

theorem agreement (m : Nat) (b : Bool) :
    Welcome.seen (install m b) ↔
      ∃i,(mount m b).bit i=true ∧ (mount m b).bit (i+10)=true ∧
         (mount m b).bit (i+20)=true :=
  (seen m b).trans ((mount m b).answer (source m b)).symm

end Rule30.TrackChime.Crank
