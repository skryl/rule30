import Rule30.QueueVetoFuseTrackPlate

/-! The installed row is itself a clock for the original eight
appendants. Its moving voltage ray agrees with the reference at
all ticks. There is no reloading or editing after time zero. -/
namespace Rule30.QueueVeto.FuseTrack
open Rotor.Front.Pair.Compass hiding after bit
open Queue.Flare (Base same inspect interior)
open Queue.Flare.Mill (slide slideRun)
open Queue.Fast (Clock)
open Queue.Binary (age body)
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Ruler (frame)
open TrackSignal
open Quick.Seven.Library.Steer.Back (repair restore)
set_option maxRecDepth 8192
set_option Elab.async false

namespace Trial
variable (a : Trial)
def d := 1-a.shift
def degree := Queue.Flare.Focus.orderOf (Queue.Fast.raw (table a.P))
theorem stride : a.ref.P=2^a.degree := Queue.Flare.Focus.power _
theorem address : a.pin<a.d := by
  have z := Beacon.west a.P (a.j+1)
  unfold d shift Span.ray;omega

def clock : Clock where
  x := a.seed
  d := a.d
  P := a.ref.P
  E := a.epoch
  H := by
    intro i l
    have z := a.address
    have v : a.ref.d≤i+a.shift := by change 1≤_;unfold d at l;omega
    rw [a.east _ _ (by omega),a.first _ (by omega),
      show frame (a.ref.row a.epoch) a.ref.P=a.ref.row (a.epoch+1) by rw [Clock.add,Nat.mul_one]]
    exact (a.ref.fixed _ _ v).trans (a.ref.fixed _ _ v).symm
  B j := (a.d-inspect (-58) (2^(a.degree+j))).toNat
  L j := by
    have z := a.address
    have f := a.pinPos
    have u := interior (-58) (2^(a.degree+j))
    rw [a.stride,←Nat.pow_add,show a.d-↑(a.d-inspect (-58) (2^(a.degree+j))).toNat=
      inspect (-58) (2^(a.degree+j)) by omega]
    exact a.exterior.changed _

theorem loaded : Queue.Binary.Loaded a.clock (table a.P) := by
  apply Eq.trans _ (Span.header a.P)
  unfold Queue.Binary.table
  congr 1
  funext i
  change a.seed (a.d+↑i.val)=a.ref.x (1+↑i.val)
  have z := a.address
  rw [a.first _ (by omega),show a.d+↑i.val+a.shift=1+↑i.val by unfold d;omega]
  exact a.ref.fixed _ _ (by change 1≤_;omega)

theorem tap : a.clock.tap (a.j+1)=a.pin := by
  let j := a.j+1
  have y : Rightmost (a.clock.row (2^j)) a.clock.x a.pin := by
    have z := a.ref.front a.epoch j
    constructor
    · change frame a.seed (a.ref.P*2^j) a.pin≠a.seed a.pin
      rw [a.rows _ _ (Int.le_refl _),a.first _ (Int.le_refl _),
        show a.pin+a.shift=a.ref.tap j by unfold j ref shift Span.ray;omega]
      exact z.1
    intro i l
    change frame a.seed (a.ref.P*2^j) i=a.seed i
    rw [a.rows _ _ (by omega),a.first _ (by omega)]
    exact z.2 _ (by unfold j ref shift Span.ray;omega)
  exact (a.clock.change j).unique y

theorem stored : a.clock.x a.clock.d=a.ref.x 1 := by
  change a.seed a.d=a.ref.x 1
  rw [a.first _ (Int.le_of_lt a.address),show a.d+a.shift=1 by unfold d;omega]
  exact a.ref.fixed _ _ (Int.le_refl _)

end Trial
end Rule30.QueueVeto.FuseTrack
