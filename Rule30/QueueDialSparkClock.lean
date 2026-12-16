import Rule30.QueueDialSparkPick

/-! The altered field is a complete clock with its original header and period and an exactly placed tap. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Spark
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

open Tower.Sentry.Canal hiding start
open Solo.Gate (port entry)
open Ruler.Logic (delta step_delta)
open Flare.Copy (flip)
open Flare.Focus (aged location)
set_option Elab.async false

structure Device extends Test where
  big : 2≤toTest.k+1

namespace Device
variable (a : Device)

def rail := raw (program a.P)++input a.W
def ref := Factor.clock a.rail
def index := a.k+1
def period := a.ref.P
def level := Flare.Focus.orderOf a.rail
def scale := 2*a.U
def before := a.ref.tap a.index
def half := a.period*2^a.index
def tune := pick a.ref.x a.before a.half
def edge := if a.tune.row (a.tune.pin+1) then a.tune.pin+1 else a.tune.pin+2
def active := a.Valid ∧ 2*a.x.length+2≤a.k

theorem bound : a.before+↑a.index<0 := Factor.room ..
theorem gap : a.before+2<0 := by
  have := a.bound
  have z : 2≤a.index := a.big
  omega

theorem done : Works a.tune a.ref.x a.before a.half := by
  have f : Rightmost (frame a.ref.x a.half) a.ref.x a.before := a.ref.change a.index
  apply result f
  · rw [half,index,Nat.pow_succ,←Nat.mul_assoc];omega
  have d := a.gap
  exact fun j l => (show Center.Edge a.ref.x 0 from (Factor.train a.rail).start).2 j (by omega)

theorem zero : Center.Edge a.tune.row a.edge := by
  have y := a.done
  have g := a.gap
  have d := y.gap
  have b := y.left
  have c := y.right
  rw [edge]
  split
  · rename_i h
    refine ⟨h,?_⟩
    intro i l
    by_cases e : i=a.tune.pin
    · rw [e,y.off]
    rw [y.west _ (by omega)]
    exact (show Center.Edge a.ref.x 0 from (Factor.train a.rail).start).2 i (by omega)
  rename_i h
  have u : a.tune.lead=a.tune.pin+2 := by
    by_cases e : a.tune.lead=a.tune.pin+1
    · exact False.elim (h (e ▸ y.on))
    omega
  refine ⟨u ▸ y.on,?_⟩
  intro i l
  by_cases e : i=a.tune.pin+1
  · rw [e];exact Bool.eq_false_iff.mpr h
  by_cases f : i=a.tune.pin
  · rw [f,y.off]
  rw [y.west _ (by omega)]
  exact (show Center.Edge a.ref.x 0 from (Factor.train a.rail).start).2 i (by omega)

theorem edgeWest : a.edge<0 := by
  have y := a.done
  have d := y.gap
  have b := y.right
  have c := a.gap
  rw [edge]
  split
  · omega
  rename_i h
  have z : a.tune.lead≠a.tune.pin+1 := fun e => h (e ▸ y.on)
  omega

theorem same : ∀ i≥1,a.tune.row i=a.ref.x i := by
  have v := a.done
  have u := v.right
  have l := a.gap
  exact fun i g => v.east _ (by omega)

def board : Clock where
  x := a.tune.row
  P := a.period
  d := 1
  E := 0
  H i l := by
    rw [Ruler.same a.same _ _ l,a.same i l]
    exact a.ref.H _ l
  B j := (1-(a.edge-2*↑(a.period*2^j : Nat))).toNat
  L j := by
    have y := a.edgeWest
    have z : 0<a.period*2^j := Nat.mul_pos a.ref.positive (Nat.two_pow_pos _)
    let t := a.period*2^j
    rw [show (1:Int)-↑(1-(a.edge-2*↑(a.period*2^j : Nat))).toNat=a.edge-2*↑t by unfold t;omega,
      frame,show a.edge-2*↑t+↑(a.period*2^j:Nat)=a.edge-↑t by unfold t;omega,
      (a.zero.after t).1,a.zero.2 _ (by unfold t;omega)]
    decide

theorem rank : a.board.tap a.index=a.tune.pin :=
  (a.board.change a.index).unique a.done.sync

end Device

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Spark
