import Rule30.QueueDialFactorBounds

/-! The common tick lands exactly on a complete-period repeat of the live command's first raw head voltage. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Factor
open Pulse (Word)
open Fast (Clock raw shape)
open Ruler (frame)
open Flare.Focus.Path (live)
open Binary (age parse Move elapsed)
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track (machine thin)
open DoubleRelay.Bobbin.Track.Timing (ten warning)
open QueueVeto.FuseTrack (Trial Ready)
open TrackSignal (atRank)
local notation "program" => TrackSignal.table
local notation "tapeAt" => HiddenTile.Ivy.Fifo.line
local notation "input" => Weave.input
set_option maxRecDepth 4200
set_option maxHeartbeats 180000
open Portal (Test)
local notation "vote" => ForwardLoom.Bobbin.Dispatch.parity
local notation "FT" => QueueVeto.FuseTrack.Trial


namespace Device
variable (a : Device)

def delay (t : Nat) := 2^a.k+2^(a.k+2)*t
def echo (t : Nat) :=
  frame (a.runner.row a.launch) (a.period*a.delay t) (a.runner.tap (a.k+1))

theorem repeats (t : Nat) : a.echo t=a.echo 0 := by
  have r := a.runner.decrease (a.k+1)
  change frame _ (a.runner.P*a.delay t) _=frame _ (a.runner.P*a.delay 0) _
  rw [delay,delay,Nat.mul_zero,Nat.add_zero,←Clock.add,←Clock.add,←Nat.add_assoc,
    Clock.periodic _ _ _ _ _ r]
  simp

theorem alignedEcho (h : a.Valid) (e : a.x.length%2=0) :
    ∃t,a.duration=a.pre+(a.launch+a.delay t) := by
  obtain ⟨q,z,r⟩ := a.aligned e
  have x := (a.span h).1
  have y := a.starts h
  have p := a.initial
  rw [Portal.stamp,age,Portal.dwell,←Nat.mul_add] at y
  rw [half,Nat.pow_succ,Nat.mul_assoc] at z
  have l : 2*Binary.body a.tape+5+4*(a.scale*a.k)<2*q :=
    Nat.lt_of_mul_lt_mul_left (by rw [←y,←z];omega)
  have u : (Binary.body a.tape+3+2*(a.scale*a.k))%2=q%2 := by
    obtain ⟨v,d⟩ := List.head?_eq_some_iff.mp h.2
    rw [d,Binary.body,r]
    cases vote a.x <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> omega
  let t := (q-(Binary.body a.tape+3+2*(a.scale*a.k)))/2
  have w : 2*q=2*Binary.body a.tape+5+4*(a.scale*a.k)+(1+4*t) := by unfold t;omega
  rw [w,Nat.mul_add (2^a.k),←y,Nat.mul_add (2^a.k),Nat.mul_one] at z
  refine ⟨t,?_⟩
  rw [delay,Nat.pow_add,show 2^2=4 from rfl,Nat.mul_assoc _ 4]
  omega

theorem contact (h : a.Valid) (e : a.x.length%2=0) :
    ∀t,a.echo t=a.voltage := by
  obtain ⟨q,z⟩ := a.alignedEcho h e
  have y : a.echo q=a.voltage := by
    change frame _ (a.runner.P*a.delay q) _=_
    rw [←Clock.add,a.visit,←z,a.synchronized,a.tap,frame,
      show a.pin+↑a.ticks=a.site by unfold pin;omega];rfl
  intro t
  rw [a.repeats t,←a.repeats q,y]

theorem launched (h : a.Valid) :
    Portal.Route a.scale a.runner (shape (program a.P)) a.k a.launch :=
  (Portal.route a.scale (p:=program a.P) (w:=input a.W) a.loaded rfl ..).mpr ⟨a.current h,rfl⟩

theorem realTime (h : a.Valid) :
    a.period*(a.pre+a.launch)<a.ticks ∧ a.ticks<a.period*(a.pre+a.next) := by
  have d : 0<a.period := a.runner.positive
  rw [←a.synchronized]
  exact ⟨Nat.mul_lt_mul_of_pos_left (a.span h).1 d,Nat.mul_lt_mul_of_pos_left (a.span h).2 d⟩

end Device

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Factor
