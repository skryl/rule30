import Rule30.WatchHeadCanalLatchBoard

/-! The modified lower half-line supports a complete raw fast
clock of the same period and age. Its marked head tap is the
one used by the physical aperture on both positive histories. -/
namespace Rule30.Cable.Latch
open Rotor.Front.Pair.Compass.Queue
open Fast (Clock)
open Ruler (frame)

set_option maxRecDepth 4500

variable (n : Nat) (a b : Bool)

theorem base : Flare.Base (start n a b) (Flare.site 0) 47 :=
  (calibrated n a b).armed.1

structure Link where
  x : Row
  ref : Clock
  entry : Nat
  startRay : Int
  room : Flare.site 0≤startRay
  period : ref.P=2
  base : Flare.Base x (Flare.site 0) 47
  trace : ∀t i,startRay≤i → frame x t i=frame (ref.row entry) t (i+(ref.tap 10-startRay))

namespace Link
variable (q : Link)
def delta := q.ref.tap 10-q.startRay
def summit := q.ref.d-q.delta
theorem bounds : Flare.site 0≤q.startRay ∧ q.startRay≤q.summit :=
  ⟨q.room,by unfold Link.summit Link.delta Clock.tap;omega⟩
theorem upper (i : Int) (h : q.startRay≤i) : q.x i=q.ref.row q.entry (i+q.delta) := by
  have g := q.trace 0 i h
  rwa [Ruler.origin,Ruler.origin] at g

theorem retained (t : Nat) (i : Int) (h : q.startRay≤i) :
    frame q.x t i=frame (q.ref.row q.entry) t (i+q.delta) := q.trace _ _ h

def clock : Clock where
  x := q.x
  d := q.summit
  P := (q.ref).P
  E := q.entry
  H := by
    intro i hi
    have h := (q.bounds).2
    rw [q.retained _ _ (by omega),q.upper _ (by omega)]
    exact (Flare.Focus.age (q.ref) (q.entry)).H _
      (by change (q.ref).d≤_;unfold Link.summit at hi;omega)
  B k := (q.summit-Flare.inspect (Flare.site 0) (2^(1+k))).toNat
  L k := by
    obtain ⟨r,s⟩ := q.bounds
    have g := Flare.interior (Flare.site 0) (2^(1+k))
    rw [q.period,show 2*2^k=2^(1+k) by rw [Nat.pow_add,Nat.pow_one],
      show q.summit-↑(q.summit-Flare.inspect (Flare.site 0) (2^(1+k))).toNat=
        Flare.inspect (Flare.site 0) (2^(1+k)) by omega]
    exact (q.base).changed _

theorem selected : (q.clock).tap (10)=q.startRay := by
  apply Rightmost.unique ((q.clock).change (10))
  have z := (Flare.Focus.age (q.ref) (q.entry)).change (10)
  rw [Flare.Focus.location] at z
  change Rightmost (frame (q.x) ((q.ref).P*2^(10)))
    (q.x) (q.startRay)
  constructor
  · rw [q.retained _ _ (by omega),q.upper _ (by omega),
      show q.startRay+q.delta=(q.ref).tap (10) by unfold Link.delta;omega]
    exact z.1
  intro i hi
  rw [q.retained _ _ (by omega),q.upper _ (by omega)]
  exact z.2 _ (by unfold Link.delta;omega)

theorem table (k : Nat) :
    (q.clock).table k (q.x)=(q.ref).table k (q.ref).x := by
  apply Eq.trans _ (Flare.Focus.agedTable (q.ref) (q.entry) k)
  unfold Clock.table
  congr 1
  funext i
  change frame (q.x) ((q.ref).P-1) (q.summit+1+↑i.val)=_
  have := (q.bounds).2
  rw [q.retained _ _ (by omega),
    show q.summit+1+↑i.val+q.delta=(q.ref).d+1+↑i.val by unfold Link.summit;omega]
  rfl

theorem loaded {p : CTS.Program} (h : q.ref.Loaded p) : q.clock.Loaded p :=
  (q.table _).trans h
end Link

def link : Link := ⟨start n a b,ref n,entry a b,startRay n,(bounds n).1,
  period n,base n a b,sameFrame n a b⟩
def clock := (link n a b).clock
theorem selected : (clock n a b).tap 10=startRay n := (link n a b).selected
theorem rawClock : (clock n a b).Loaded (program n) := (link n a b).loaded (loadedRef n)

theorem location : (clock n a b).tap (10)+↑(date n a)=spot n a := by
  rw [selected];rfl

theorem entrance : (clock n a b).E=launch 0 (raw a b) := rfl
theorem tick : (clock n a b).P=2 := rfl

end Rule30.Cable.Latch
