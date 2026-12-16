import Rule30.QueueDialFactorClock

/-! Fixed common physical actuation transfers the generated parity voltage to the prepared stationary receiver. -/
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

def voltage := run a.seed a.ticks a.site

theorem positiveU : 0<a.U := Nat.lt_of_lt_of_le (Nat.two_pow_pos _) (Nat.le_add_right _ _)
theorem positiveQuota : 0<a.quota := Nat.mul_pos a.positiveU (Nat.succ_pos _)

theorem aligned (e : a.x.length%2=0) :
    ∃q,1+a.duration=half a.k*q ∧ q%2=(vote a.x).toNat := by
  have f := phase a.k a.x.length a.positiveQuota (Portal.mirror a.x)
  rw [Portal.matching e] at f
  exact f

theorem absolute (t : Nat) (i : Int) (l : a.pin≤i) :
    frame a.seed (a.period*t) i=a.ref.row (a.rate*(1+t)) (i+a.shift) := by
  rw [period,Nat.mul_assoc,a.rows _ _ l,Nat.mul_add a.rate 1,Nat.mul_one]

theorem bit (t q : Nat) (h : 1+t=half a.k*q) :
    frame a.seed (a.period*t) a.pin=decide (q%2=1) := by
  rw [a.absolute _ _ (Int.le_refl _),h,Nat.mul_left_comm,
    show a.pin+a.shift=a.ref.tap (a.k+1) by unfold shift;omega,ref,pulse,
    weighted _ _ a.oddRate]

theorem value (e : a.x.length%2=0) : a.voltage=vote a.x := by
  obtain ⟨q,z,y⟩ := a.aligned e
  have g := a.bit _ _ z
  rw [frame,a.synchronized,show a.pin+↑a.ticks=a.site by unfold pin;omega,y] at g
  rw [voltage,g];cases vote a.x <;> rfl

theorem ready (l : 10≤a.k) (e : a.x.length%2=0) :
    QueueVeto.FuseTrack.Ready a.seed a.ticks := by
  obtain ⟨q,z,_⟩ := a.aligned e
  refine ⟨a.base,?_⟩
  change ∀ i,a.site<i → i≤a.site+11 → run a.seed a.ticks i=false
  intro i b c
  let r := i-↑a.ticks
  have d : a.pin<r := by unfold r pin;omega
  have f : a.ref.tap (a.k+1)<r+a.shift := by unfold shift;omega
  have y : r+a.shift<0 := by
    have w : a.ref.tap (a.k+1)+↑(a.k+1:Nat)<0 := room a.rail _
    unfold shift r pin;omega
  have u := a.absolute a.duration r (by omega)
  rw [frame,a.synchronized,show r+↑a.ticks=i by unfold r;omega,z,Nat.mul_left_comm,
    half,←Nat.zero_add (2^(a.k+1)*(a.rate*q)),Clock.periodic _ _ _ _ _ f,Clock.zero] at u
  exact u.trans ((train a.rail).start.2 _ y)

end Device

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Factor
