import Rule30.CompassBellApertureSevenSoundRelayCausal
import Rule30.CompassBellApertureSevenSoundPowerTaps

/-! A translated controller retains the entire eastern table,
including every calibrated tap closer to the top. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound
open Rotor.Front.Pair.Compass.Queue
open Flare
open ForwardLoom.Spark (Local Ready)
open SparseTag (Bits)

namespace RelayGate.Controller
variable (q : Controller)

theorem retained (k : Nat) (l : k≤q.k) :
    q.clock.tap k=q.ref.tap k-q.shift := by
  have d : q.ray≤q.ref.tap k-q.shift := by
    unfold shift
    rcases Nat.lt_or_eq_of_le l with z|z
    · have := q.ref.decreasing z
      omega
    rw [z];omega
  apply Rightmost.unique (q.clock.change k)
  have a := (Focus.age q.ref q.entry).change k
  rw [Focus.location] at a
  change Rightmost (Ruler.frame q.physical (q.ref.P*2^k)) q.physical _
  constructor
  · rw [q.trace _ _ d,q.above _ d,Int.sub_add_cancel]
    exact a.1
  intro j h
  rw [q.trace _ _ (by omega),q.above _ (by omega)]
  exact a.2 _ (by omega)

theorem tangent (k : Nat) (l : k≤q.k) (n : Nat) :
    q.clock.row n (q.clock.tap k)=q.ref.row (q.entry+n) (q.ref.tap k) := by
  rw [q.retained k l]
  have d : q.ray≤q.ref.tap k-q.shift := by
    unfold shift
    rcases Nat.lt_or_eq_of_le l with z|z
    · have := q.ref.decreasing z;omega
    rw [z];omega
  change Ruler.frame q.physical (q.ref.P*n) _=_
  rw [q.trace _ _ d,Int.sub_add_cancel,q.ref.add]

theorem lit (m e s i : Nat) (l : ForwardLoom.Spark.rank i≤q.k)
    (u : q.entry=Bank.gain m*e)
    (h : ForwardLoom.Spark.Ready ForwardLoom.Spark.empty (Bank.master q.ref m 0) i) :
    Local ForwardLoom.Spark.empty (Balance.relocate (Bank.master q.clock m e) s) i := by
  let c := Bank.master q.clock m e
  apply (h.localAt e).transport (a:=Balance.relocate c s) rfl
  intro n
  rw [ForwardLoom.Spark.tap,ForwardLoom.Spark.tap,Balance.shiftedTap,Focus.aged,Focus.location]
  have a : (Balance.relocate c s).row n=view (c.row n) s :=
    Balance.translated c.x s (c.P*n)
  rw [a,view,Int.add_sub_cancel]
  unfold c
  rw [Bank.tap,Bank.row,Bank.tap,Bank.row,q.tangent _ l,Nat.mul_add,u]

def spread (q : Controller) (r : Int) (a : Flare.Focus.origin q.ref r) (m : Nat) : Shell.Strip where
  x := view q.physical m
  width := (q.strip r a).width +533*m
  left := Shell.start (Shell.across (deliver q.waiting) m)
  right := by
    intro i l
    exact (q.strip r a).right (i-533*↑m) (by omega)

theorem extent (q : Controller) (r : Int) (a : Flare.Focus.origin q.ref r) (m : Nat) :
    (spread q r a m).width=(r-(q.ref.tap q.k-(q.ray+533*↑m))).toNat := by
  have v : q.ref.tap q.k≤q.ref.d := by unfold Fast.Clock.tap;omega
  have w := a.1
  have u : 0≤q.ray := by
    unfold Controller.ray Controller.mouth pin zero port stage RelayGate.shift Shell.base Shell.distance Tower.Sentry.Canal.site
    omega
  change (r-q.shift).toNat+533*m=_
  unfold Controller.shift
  omega

end RelayGate.Controller
end Rule30.Watched.Control.Seven.Edge.Sound
