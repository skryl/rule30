import Rule30.QueueDialFactorPlate

/-! Odd clock dilation preserves all taps. A preliminary wait puts the first launch at the literal tape age. -/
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

namespace Device
variable (a : Device)

def d := 1-a.shift
def degree := Flare.Focus.orderOf a.rail
theorem stride : a.ref.P=2^a.degree := Flare.Focus.power _
theorem address : a.pin<a.d := by
  have z := west a.rail (a.k+1)
  unfold d shift ref;omega

def baseClock : Clock where
  x := a.seed
  d := a.d
  P := a.ref.P
  E := a.rate
  H := by
    intro i l
    have z := a.address
    have v : a.ref.d≤i+a.shift := by change 1≤_;unfold d at l;omega
    rw [a.east _ _ (by omega),a.first _ (by omega),
      show frame (a.ref.row a.rate) a.ref.P=a.ref.row (a.rate+1) by rw [Clock.add,Nat.mul_one]]
    exact (a.ref.fixed _ _ v).trans (a.ref.fixed _ _ v).symm
  B j := (a.d-inspect (-58) (2^(a.degree+j))).toNat
  L j := by
    have z := a.address
    have f := a.pinPos
    have u := interior (-58) (2^(a.degree+j))
    rw [a.stride,←Nat.pow_add,show a.d-↑(a.d-inspect (-58) (2^(a.degree+j))).toNat=
      inspect (-58) (2^(a.degree+j)) by omega]
    exact a.exterior.changed _

theorem baseTap : a.baseClock.tap (a.k+1)=a.pin := by
  let j := a.k+1
  have y : Rightmost (a.baseClock.row (2^j)) a.baseClock.x a.pin := by
    have z := a.ref.front a.rate j
    constructor
    · change frame a.seed (a.ref.P*2^j) a.pin≠a.seed a.pin
      rw [a.rows _ _ (Int.le_refl _),a.first _ (Int.le_refl _),
        show a.pin+a.shift=a.ref.tap j by unfold j shift;omega]
      exact z.1
    intro i l
    change frame a.seed (a.ref.P*2^j) i=a.seed i
    rw [a.rows _ _ (by omega),a.first _ (by omega)]
    exact z.2 _ (by unfold j shift;omega)
  exact (a.baseClock.change j).unique y


def scaled := TrackSync.stride a.baseClock a.oddRate a.epoch
def pre := a.epoch-1
def runner : Clock where
  x := a.scaled.row a.pre
  P := a.scaled.P
  d := a.scaled.d
  E := a.epoch
  H i l := by
    change frame (a.scaled.row a.pre) a.scaled.P i=_
    rw [show frame (a.scaled.row a.pre) a.scaled.P=a.scaled.row (a.pre+1) by rw [Clock.add,Nat.mul_one]]
    exact (a.scaled.fixed _ _ l).trans (a.scaled.fixed _ _ l).symm
  B j := a.scaled.distance j
  L j := by
    have z := (a.scaled.front a.pre j).1
    rw [Clock.add] at z
    exact z

theorem tap : a.runner.tap (a.k+1)=a.pin := by
  have e (j : Nat) : a.runner.tap j=a.scaled.tap j := by
    apply (a.runner.change j).unique
    have z := a.scaled.front a.pre j
    rw [Clock.add] at z
    exact z
  rw [e,scaled,TrackSync.kept,baseTap]

theorem literal (i : Nat) (l : i<a.rail.length) :
    a.seed (a.d+↑i)=a.rail[i] := by
  have z := a.address
  rw [a.first _ (by omega),show a.d+↑i+a.shift=1+↑i by unfold d;omega]
  rw [Clock.fixed _ _ _ (by change 1≤_;omega)]
  exact header a.rail i l

theorem loaded : Binary.Loaded a.runner (program a.P) := by
  unfold Binary.Loaded Binary.table
  apply List.ext_getElem
  · rw [List.length_ofFn]
  intro i _ g
  rw [List.getElem_ofFn]
  change a.scaled.row a.pre (a.d+↑i)=_
  rw [Clock.fixed _ _ _ (by change a.d≤_;omega)]
  change a.seed (a.d+↑i)=_
  exact (a.literal i (by rw [rail,List.length_append];omega)).trans (List.getElem_append_left g)

theorem visit (u : Nat) : a.runner.row u=frame a.seed (a.period*(a.pre+u)) := by
  rw [Nat.mul_add,Ruler.add];rfl

end Device

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Factor
