import Rule30.CompassBellApertureSevenSoundRelayStage
import Rule30.CompassBellApertureSevenSoundPatch

/-! Mount a power-of-two Queue clock above a controller with
arbitrary literals. The clock table and its eastern traces are
unchanged forever on the same physical orbit. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.RelayGate
open Rotor.Front.Pair.Compass.Queue
open Fast (Clock)
open Tower.Sentry
open Flare
open Canal.Latch (fit fitted)

structure Controller extends Shell.Feed where
  wires : List Bool

namespace Controller
variable (q : Controller)

def endAt := stage q.t q.wires.length
def mouth := pin q.t q.wires.length
def ray := q.mouth-↑q.t
def shift := q.ref.tap q.k-q.ray
def summit := q.ref.d-q.shift
def upper : Row := fun i => q.ref.row q.entry (i+q.shift)
def physical := fit q.upper q.t (q.mouth-1) (target q.t q.wires)

theorem waiting : Ready q.physical q.t q.wires := by
  intro i h
  rw [physical,(fitted q.upper q.t (q.mouth-1) (target q.t q.wires)).1]
  change (if i≤q.mouth-1 then target q.t q.wires i else run q.upper q.t i)=_
  exact if_pos (by change i<q.mouth at h;omega)

theorem back : Canal.Lower q.physical 0 0 := Shell.start (deliver q.waiting)

theorem above (i : Int) (h : q.ray≤i) :
    q.physical i=q.ref.row q.entry (i+q.shift) :=
  (fitted q.upper q.t (q.mouth-1) (target q.t q.wires)).2 0
    (by omega) _ (by unfold ray at h;omega)

theorem translated (u : Nat) (i : Int) :
    run q.upper u i=run (q.ref.row q.entry) u (i+q.shift) := by
  induction u generalizing i with
  | zero => rfl
  | succ u ih =>
    rw [run,run,Rule30.step,Rule30.step,ih,ih,ih]
    congr 2 <;> omega

theorem trace (u : Nat) (i : Int) (h : q.ray≤i) :
    Ruler.frame q.physical u i=Ruler.frame (q.ref.row q.entry) u (i+q.shift) := by
  have a : ∀ k≥q.ray,q.physical k=q.upper k := q.above
  rw [Ruler.same a _ _ h,Ruler.frame,Ruler.frame,translated]
  congr 1
  omega

theorem sample {u : Nat} (e : q.t=q.ref.P*u) (i : Nat) :
    run q.physical q.t (q.mouth+↑i)=q.ref.row (q.entry+u) (q.ref.tap q.k+↑i) := by
  have w := q.trace q.t (q.ray+↑i) (by omega)
  rw [Ruler.frame,show q.ray+↑i+↑q.t=q.mouth+↑i by unfold ray;omega,
    show q.ray+↑i+q.shift=q.ref.tap q.k+↑i by unfold shift;omega] at w
  rw [w,Clock.add,←e]

theorem orderAt : q.ray≤q.summit := by unfold summit shift Clock.tap;omega

def clock : Fast.Clock where
  x := q.physical
  d := q.summit
  P := q.ref.P
  E := q.entry
  H := by
    intro i hi
    have l := q.orderAt
    rw [q.trace _ _ (by omega),q.above _ (by omega)]
    exact (Focus.age q.ref q.entry).H _ (by change q.ref.d≤_;unfold summit at hi;omega)
  B j := Canal.witness 0 q.summit (q.ref.P*2^j)
  L j := by
    rw [q.power,←Nat.pow_add]
    exact q.back.changed q.summit _

theorem selected : q.clock.tap q.k=q.ray := by
  apply Rightmost.unique (q.clock.change q.k)
  have b := (Focus.age q.ref q.entry).change q.k
  rw [Focus.location] at b
  change Rightmost (Ruler.frame q.physical (q.ref.P*2^q.k)) q.physical q.ray
  constructor
  · rw [q.trace _ _ (by omega),q.above _ (by omega),
      show q.ray+q.shift=q.ref.tap q.k by unfold shift;omega]
    exact b.1
  intro i hi
  rw [q.trace _ _ (by omega),q.above _ (by omega)]
  exact b.2 _ (by unfold shift;omega)

theorem table (k : Nat) : q.clock.table k q.physical=q.ref.table k q.ref.x := by
  apply Eq.trans _ (Flare.Focus.agedTable q.ref q.entry k)
  unfold Clock.table
  congr 1
  funext i
  change Ruler.frame q.physical (q.ref.P-1) (q.summit+1+↑i.val)=_
  have := q.orderAt
  rw [q.trace _ _ (by omega),show q.summit+1+↑i.val+q.shift=q.ref.d+1+↑i.val by
    unfold summit;omega]
  rfl

theorem loaded {p : CTS.Program} (h : q.ref.Loaded p) : q.clock.Loaded p :=
  (q.table _).trans h

theorem location : q.clock.tap q.k+↑q.t=q.mouth := by
  rw [selected,ray,Int.sub_add_cancel]

theorem sense {u : Nat} (e : q.t=q.ref.P*u) :
    run q.physical q.t q.mouth=q.ref.row (q.entry+u) (q.ref.tap q.k) := by
  have g := q.sample e 0
  rwa [Int.natCast_zero,Int.add_zero,Int.add_zero] at g

def strip (r : Int) (a : Focus.origin q.ref r) : Shell.Strip where
  x := q.physical
  width := (r-q.shift).toNat
  left := q.back
  right := by
    intro i h
    have w : q.ref.tap q.k≤q.ref.d := by unfold Fast.Clock.tap;omega
    have v := a.1
    rw [q.above i (by unfold shift at h;omega)]
    exact Focus.blank q.ref r a _ _ (by omega)

end Controller
end Rule30.Watched.Control.Seven.Edge.Sound.RelayGate
