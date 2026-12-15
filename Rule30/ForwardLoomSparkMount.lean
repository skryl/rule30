import Rule30.ForwardLoomSparkRate
import Rule30.CompassQueueFlareColumnFocus
import Rule30.CompassQueueFlareHeartbeatPrograms

/-! Keep the entire ray from the calibrated empty tap and put
a fixed active-high Flare opening directly below it. -/
namespace Rule30.ForwardLoom.Spark
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open Ruler (frame)

def probe (t : Nat) := Key.tap (Focus.station t)
def ray (t : Nat) := probe t-↑t

theorem geometry (t : Nat) : probe t=159+104*↑t := by
  unfold probe Key.tap Focus.station Key.address gate
  omega

structure Mount where
  ref : Clock
  exponent : Nat
  power : ref.P=2^exponent
  t : Nat
  command : Nat

namespace Mount
variable (q : Mount) (e : Nat)

def shift := q.ref.tap (rank q.command)-ray q.t
def source : Row := fun i => q.ref.row e (i+q.shift)
def physical := Key.load (q.source e) q.t (Focus.station q.t) true

theorem opening : Key.Open (run (q.physical e) q.t) (Focus.station q.t) true :=
  Key.opens ..

theorem awake : Armed (q.physical e) (site 0) := Column.prepared (q.opening e)

def summit := q.ref.d-q.shift

theorem limits : (site 0)≤ray q.t ∧ ray q.t≤q.summit := by
  constructor
  · rw [ray,geometry];unfold site;omega
  unfold summit shift Clock.tap
  omega

theorem initial (i : Int) (h : ray q.t≤i) :
    q.physical e i=q.ref.row e (i+q.shift) :=
  Key.saved (q.source e) q.t (Focus.station q.t) true 0 i (by unfold ray probe at h;omega)

theorem translated (u : Nat) (i : Int) :
    run (q.source e) u i=run (q.ref.row e) u (i+q.shift) := by
  induction u generalizing i with
  | zero => rfl
  | succ u ih =>
    rw [run,run,Rule30.step,Rule30.step,ih,ih,ih]
    congr 2 <;> omega

theorem trace (u : Nat) (i : Int) (h : ray q.t≤i) :
    frame (q.physical e) u i=frame (q.ref.row e) u (i+q.shift) := by
  have b : ∀k≥ray q.t,q.physical e k=q.source e k := q.initial e
  rw [Ruler.same b _ _ h,frame,frame,q.translated]
  congr 1
  omega

theorem contact {u : Nat} (h : q.t=q.ref.P*u) :
    run (q.physical e) q.t (probe q.t)=q.ref.row (e+u) (q.ref.tap (rank q.command)) := by
  have w := q.trace e q.t (ray q.t) (Int.le_refl _)
  rw [frame,show ray q.t+↑q.t=probe q.t by unfold ray;omega,
    show ray q.t+q.shift=q.ref.tap (rank q.command) by unfold shift;omega] at w
  rw [w,Clock.add,←h]

def mounted : Clock where
  x := q.physical e
  d := q.summit
  P := q.ref.P
  E := e
  H := by
    intro i hi
    have h := q.limits.2
    rw [q.trace _ _ _ (by omega),q.initial _ _ (by omega)]
    exact (Focus.age q.ref e).H _ (by change q.ref.d≤_;unfold summit at hi;omega)
  B k := (q.summit-inspect (site 0) (2^(q.exponent+k))).toNat
  L k := by
    obtain ⟨a,b⟩ := q.limits
    have g := interior (site 0) (2^(q.exponent+k))
    rw [q.power,←Nat.pow_add,show q.summit-↑(q.summit-inspect (site 0)
      (2^(q.exponent+k))).toNat=inspect (site 0) (2^(q.exponent+k)) by omega]
    exact (q.awake e).1.changed _

theorem table (k : Nat) : (q.mounted e).table k (q.physical e)=q.ref.table k q.ref.x := by
  apply Eq.trans _ (Focus.agedTable q.ref e k)
  unfold Clock.table
  congr 1
  funext i
  change frame (q.physical e) (q.ref.P-1) (q.summit+1+↑i.val)=_
  have := q.limits.2
  rw [q.trace _ _ _ (by omega),show q.summit+1+↑i.val+q.shift=q.ref.d+1+↑i.val by
    unfold summit;omega]
  rfl

end Mount
end Rule30.ForwardLoom.Spark
