import Rule30.TrackChimeCycleBoard

/-! A nonblank western control can invert the raw moving tap.
One optional delay of 35 half periods restores the real head
polarity without changing the phase modulo 35. -/
namespace Rule30.TrackChime.Cycle
open Rotor.Front.Pair.Compass.Queue
open HiddenTile.Ivy.Fifo (Word)
open Fast (Clock)
open TrackUniform (gate pack)
open DoubleRelay.Bobbin.Track hiding frame
open ForwardLoom.Spur
open Walker (Hands)
open TrackTriplet (stream rest)
set_option Elab.async false
set_option maxHeartbeats 1400000

def count (c : Clock) (j : Nat) := if c.x (c.tap (j+1)) then 105 else 70
def pause (c : Clock) (j : Nat) := 2^(j+1)*count c j

theorem phase (c : Clock) (j : Nat) : pause c j%35=0 := by
  unfold pause count
  split <;> omega

theorem unmask (c : Clock) (j : Nat) (u : Word) :
    c.row (launch j u+skip j false+pause c j) (c.tap (j+1))=u.headD false := by
  have z : launch j u+skip j false+pause c j=
      0+2^(j+1)*(body u/2+2+count c j) := by
    rw [formula,skip,if_neg (by decide),pause,Nat.zero_add,Nat.mul_add _ _ (count c j)]
    congr 1
    rw [Nat.pow_succ,Nat.mul_assoc,Nat.mul_add _ _ 1,Nat.mul_one]
    rw [Nat.mul_add 2,twice u,Nat.mul_add (2^j)]
    omega
  rw [z,c.stride,c.zero,count]
  cases u with
  | nil => cases c.x (c.tap (j+1)) <;> decide +kernel
  | cons b w =>
    cases b <;> cases c.x (c.tap (j+1)) <;>
      simp [body,Bool.toNat] <;> omega

namespace Board
variable {P w : Word} {H : Prop} (a : Board P w)

def due (i : Nat) (v : Hands) :=
  (gate P w).P * (TrackTriplet.first w + v.elapsed + skip (3*i) false + pause a.device (3*i))

def look (i : Nat) (v : Hands) :=
  let t := a.due i v
  run a.x t (a.device.tap (3*i+1)+↑t)

def schedule : Nat → Hands
  | 0 => ⟨0,3*(TrackTriplet.init w).length⟩
  | i+1 =>
    let v := schedule i
    Walker.advance (Latch.table P) i v (a.look i v)

def tick (i : Nat) := a.due i (a.schedule i)
def pin (i : Nat) := a.device.tap (3*i+1)+↑(a.tick i)
def bit (i : Nat) := run a.x (a.tick i) (a.pin i)

theorem capture (g : Latch.Emitter P w H) (i : Nat) :
    a.look i (TrackTriplet.arm P w i)=stream P w i := by
  have f : TrackTriplet.first w+(TrackTriplet.arm P w i).elapsed=launch (3*i) (rest P w i) :=
    (Walker.follows (Latch.table P) (TrackTriplet.init w) i (g.ongoing i)).1
  rw [look,due,f]
  have e := unmask a.device (3*i) (rest P w i)
  rw [Clock.row,Ruler.frame,show a.device.x=a.x from rfl,show a.device.P=(gate P w).P from rfl] at e
  exact e

theorem follows (g : Latch.Emitter P w H) (i : Nat) :
    a.schedule i=TrackTriplet.arm P w i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [schedule]
    rw [ih,a.capture g,←TrackTriplet.valid g]
    rfl

theorem read (g : Latch.Emitter P w H) (i : Nat) :
    a.bit i=TrackTriplet.samples P w i := by
  change a.look i (a.schedule i)=_
  rw [a.follows g,a.capture g,TrackTriplet.valid g]

theorem date (g : Latch.Emitter P w H) (i : Nat) :
    a.tick i=(gate P w).P * (TrackTriplet.first w+TrackTriplet.moment P w i+pause a.device (3*i)) := by
  rw [tick,a.follows g,due,TrackTriplet.moment,Nat.add_assoc (TrackTriplet.first w) (TrackTriplet.arm P w i).elapsed]

end Board
end Rule30.TrackChime.Cycle
