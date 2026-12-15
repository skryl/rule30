import Rule30.CompassBellApertureSevenSoundReception
import Rule30.CompassQueueFlareFocusOrigin
import Rule30.WatchHeadCanalFit

/-! Any loaded power-of-two Queue clock can be mounted above the
receiver. The chosen tap and every higher ray keep their real values.
The fitting target stops strictly before the tap. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Shell
open Rotor.Front.Pair.Compass.Queue
open Fast (Clock)
open Tower.Sentry
open Ruler (frame)
open Flare
open Canal.Latch (fit fitted)

structure Feed where
  t : Nat
  ref : Fast.Clock
  k : Nat
  entry : Nat
  order : Nat
  power : ref.P=2^order

namespace Feed
variable (q : Feed)

def endAt := base q.t 0
def mouth := q.endAt+33
def ray := q.mouth-↑q.t
def shift := q.ref.tap q.k-q.ray
def summit := q.ref.d-q.shift
def upper : Row := fun i => q.ref.row q.entry (i+q.shift)
def physical := fit q.upper q.t (q.endAt+32) (Canal.lay q.endAt 6 plate)

theorem waiting : Prepared (run q.physical q.t) q.endAt := by
  have g := (fitted q.upper q.t (q.endAt+32) (Canal.lay q.endAt 6 plate)).1
  constructor
  · intro i
    rw [physical,g]
    let j := q.endAt-↑i
    change (if j≤q.endAt+32 then Canal.lay q.endAt 6 plate j else run q.upper q.t j)=_
    rw [if_pos (by unfold j;omega)]
    exact Canal.lower _ _ _ i
  intro i l
  rw [physical,g]
  let j := q.endAt+1+↑i
  change _=(if j≤q.endAt+32 then Canal.lay q.endAt 6 plate j else run q.upper q.t j)
  rw [if_pos (by unfold j;omega)]
  exact (Canal.upper _ _ _ i).symm

theorem back : Canal.Lower q.physical 0 0 := Canal.Latch.initial (n:=0) (shield q.waiting.1)

theorem above (i : Int) (h : q.ray≤i) :
    q.physical i=q.ref.row q.entry (i+q.shift) :=
  (fitted q.upper q.t (q.endAt+32) (Canal.lay q.endAt 6 plate)).2 0
    (by omega) _ (by unfold ray mouth at h;omega)

theorem translated (u : Nat) (i : Int) :
    run q.upper u i=run (q.ref.row q.entry) u (i+q.shift) := by
  induction u generalizing i with
  | zero => rfl
  | succ u ih =>
    rw [run,run,Rule30.step,Rule30.step,ih,ih,ih]
    congr 2 <;> omega

theorem trace (u : Nat) (i : Int) (h : q.ray≤i) :
    frame q.physical u i=frame (q.ref.row q.entry) u (i+q.shift) := by
  have a : ∀ k≥q.ray,q.physical k=q.upper k := q.above
  rw [Ruler.same a _ _ h,frame,frame,translated]
  congr 1
  omega

theorem sample {u : Nat} (e : q.t=q.ref.P*u) (i : Nat) :
    run q.physical q.t (q.mouth+↑i)=q.ref.row (q.entry+u) (q.ref.tap q.k+↑i) := by
  have w := q.trace q.t (q.ray+↑i) (by omega)
  rw [frame,show q.ray+↑i+↑q.t=q.mouth+↑i by unfold ray;omega,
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
  change Rightmost (frame q.physical (q.ref.P*2^q.k)) q.physical q.ray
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
  change frame q.physical (q.ref.P-1) (q.summit+1+↑i.val)=_
  have := q.orderAt
  rw [q.trace _ _ (by omega),show q.summit+1+↑i.val+q.shift=q.ref.d+1+↑i.val by
    unfold summit;omega]
  rfl

theorem loaded {p : CTS.Program} (h : q.ref.Loaded p) : q.clock.Loaded p :=
  (q.table _).trans h

theorem location : q.clock.tap q.k+↑q.t=q.mouth := by
  rw [selected,ray,Int.sub_add_cancel]

theorem sense {u : Nat} (e : q.t=q.ref.P*u) {a : Bool}
    (h : q.ref.row (q.entry+u) (q.ref.tap q.k)=a) : At q.physical q.t 0 a := by
  have w := q.sample e 0
  rw [Int.natCast_zero,Int.add_zero,Int.add_zero,h] at w
  exact ⟨q.waiting,w⟩

theorem follows {u : Nat} (e : q.t=q.ref.P*u) :
    (alarmBit.eventually q.physical ↔ q.ref.row (q.entry+u) (q.ref.tap q.k)=true) ∧
    (Failed q.physical ↔ q.ref.row (q.entry+u) (q.ref.tap q.k)=true) :=
  verdict (q.sense e rfl)

end Feed
end Rule30.Watched.Control.Seven.Edge.Sound.Shell
