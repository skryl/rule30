import Rule30.QueueDialFactorField

/-! One opportunity at a common site and ordinary tick. Each label chooses a multiplier of the clock stride. -/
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


open Flare (Base same inspect interior)
open Flare.Mill (slide slideRun)
open Quick.Seven.Library.Steer.Back (repair restore)

structure Device extends Test

namespace Device
variable (a : Device)

def rail := raw (program a.P)++input a.W
def ref := clock a.rail
def rate := product a.k a.x.length a.x
def other := product a.k a.x.length (Portal.mirror a.x)
def floor := low a.k a.x.length^a.x.length
def quota := a.U*(a.k+1)
def size := cycles a.k a.quota
def scale := a.floor*a.U
def duration := a.other*a.size
def period := a.ref.P*a.rate
def ticks := a.ref.P*((low a.k a.x.length*high a.k a.x.length)^a.x.length*a.size)
def site := QueueVeto.FuseTrack.siteAt a.ticks
def pin := a.site-↑a.ticks
def shift := a.ref.tap (a.k+1)-a.pin
def raw := slide (a.ref.row a.rate) a.shift
def plate : Row := fun i => if i<a.site then Flare.bit (124+(i-a.site))
    else run a.raw a.ticks i
def seed := repair a.raw a.ticks (a.site-1) a.plate

theorem prepared :
    run a.seed a.ticks=a.plate ∧
    ∀ v≤a.ticks,∀ i>a.site-1-↑a.ticks+↑v,run a.seed v i=run a.raw v i := by
  exact restore (fun i l => by rw [plate,if_neg (by omega)])

theorem base : Base (run a.seed a.ticks) a.site 124 := by
  intro i l
  rw [a.prepared.1,plate,if_pos l]

theorem exterior : Base a.seed (-58) 47 := by
  intro i l
  have z := Flare.Back.past a.base i (by unfold site QueueVeto.FuseTrack.siteAt;omega)
  rw [z];exact same (by unfold site QueueVeto.FuseTrack.siteAt;omega)

theorem pinPos : 0<a.pin := by unfold pin site QueueVeto.FuseTrack.siteAt;omega

theorem first (i : Int) (l : a.pin≤i) :
    a.seed i=a.ref.row a.rate (i+a.shift) := by
  have g := a.prepared.2 0 (Nat.zero_le _) i (by unfold pin at l;omega)
  rw [run,run,raw,slide] at g
  exact g

theorem east (t : Nat) (i : Int) (l : a.pin≤i) :
    frame a.seed t i=frame (a.ref.row a.rate) t (i+a.shift) := by
  have q : ∀ i≥a.pin,a.seed i=a.raw i := by
    intro r k
    rw [raw,slide,a.first r k]
  rw [Ruler.same q t _ l,frame,frame,raw,slideRun,slide]
  congr 1;omega

theorem rows (n : Nat) (i : Int) (l : a.pin≤i) :
    frame a.seed (a.ref.P*n) i=a.ref.row (a.rate+n) (i+a.shift) := by
  rw [a.east _ _ l,←Clock.add]


theorem synchronized : a.period*a.duration=a.ticks := by
  rw [period,duration,ticks,Nat.mul_assoc,←Nat.mul_assoc a.rate,rate,other,shared]

theorem oddRate : a.rate%2=1 := odd ..

end Device

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Factor
