import Rule30.ForwardLoomPivotBoard

/-! The two phase translations differ from the original input
launch by exactly one common dyadic period. A single raw reader at
age zero recovers both operands and all of the prefix bits. -/
namespace Rule30.ForwardLoom.Pivot
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue.Fast (Clock precision comparison)
open Rotor.Front.Pair.Compass.Queue (launch)
open Rotor.Front.Pair.Compass.Pulse (Word)
open Spark (Mount Local tap empty)
open Spark.Source (program)
open Cadence (wait tapWait rowWait loadedWait socket)

variable (n i : Nat) (u v : Word)

def reader := (mount n).clock (selected n) (initial n i v)
def clock := wait (reader n i v) (delay n i u) (launch 0 (u++v))

theorem loadedBase : (reader n i v).Loaded program :=
  ((mount n).saved (selected n) (initial n i v)
    (Rotor.Front.Pair.Compass.Queue.Fast.shape program).sum).trans
    (Spark.header (Focus.literal program) empty (index n+1))

theorem literal : (clock n i u v).Loaded program :=
  loadedWait (reader n i v) (delay n i u) (launch 0 (u++v)) (loadedBase n i v)

theorem rateBase : (reader n i v).P=period n := by
  rw [reader,Mount.rateAt]
  change (panel n).P*rate n=_
  rw [dyadic];rfl

theorem pace : (clock n i u v).P=period n := rateBase n i v

theorem built : board n i u v=(reader n i v).row (delay n i u) := by
  rw [Clock.row,rateBase];rfl

theorem wrapped : board n i u v=(clock n i u v).x := built n i u v

theorem tapAt (k : Nat) : (clock n i u v).tap k=(reader n i v).tap k :=
  tapWait (reader n i v) (delay n i u) (launch 0 (u++v)) k

theorem rowAt (d : Nat) : (clock n i u v).row d=(reader n i v).row (delay n i u+d) :=
  rowWait (reader n i v) (delay n i u) (launch 0 (u++v)) d

theorem original (h : u.length=span n i) (l : i≤n) (w : Word) (e : w.length≤size n) :
    let q := mount n
    (q.ref0 (selected n)).parse (q.view (board n i u v)) 0 w=true ↔ u++v=w := by
  have a : precision 0 w≤Spark.rank (index n) := by
    have := margin n
    unfold precision Spark.rank;omega
  have b : 2^(precision 0 w)∣cycle n := Nat.pow_dvd_pow 2 (by unfold Spark.rank at a;omega)
  dsimp only
  rw [built,reader,(mount n).parse _ _ _ _ _ a,aligned n h l v,
    Nat.add_mod,Nat.mod_eq_zero_of_dvd b,Nat.zero_add,Nat.mod_mod]
  exact comparison ..

theorem light (h : u.length=span n i) (l : i≤n) {k : Nat} (a : k≤index n) :
    Local empty (clock n i u v) k := by
  let q := mount n
  have g := q.light (selected n) (launch 0 (u++v)) (show k≤q.command from a) (prepared n a)
  apply g.transport (a:=clock n i u v) rfl
  intro d
  have p : Spark.rank k≤Spark.rank q.command := by
    change Spark.rank k≤Spark.rank (index n)
    unfold Spark.rank;omega
  have z : Spark.ray q.t≤q.ref.tap (Spark.rank k)-q.shift := by
    unfold Mount.shift
    rcases Nat.lt_or_eq_of_le p with f|f
    · have := q.ref.decreasing f;omega
    rw [f];omega
  rw [tap,tap,tapAt,rowAt]
  unfold reader
  change (q.clock (selected n) (initial n i v)).row (delay n i u+d)
    ((q.clock (selected n) (initial n i v)).tap (Spark.rank k))=_
  rw [q.notch _ _ _ p,q.notch _ _ _ p,q.traced _ _ _ _ z,q.traced _ _ _ _ z,
    Int.sub_add_cancel,←Nat.add_assoc,aligned n h l v,Nat.add_assoc,Nat.add_comm (cycle n),cycle]
  let c := Lens.stretch q.ref (selected n) 0
  have r : c.tap (3*index n+4)<q.ref.tap (Spark.rank k) := by
    rw [show c.tap _=q.ref.tap _ from Lens.tap ..]
    exact q.ref.decreasing (by unfold Spark.rank;omega)
  simpa only [Nat.mul_one] using c.periodic (launch 0 (u++v)+d) _ 1 _ r

theorem position (h : u.length=span n i) (l : i≤n) :
    tap (clock n i u v) (index n)+↑(ticks n i u)=pin n i u := by
  rw [tap,tapAt]
  have g : (reader n i v).tap (Spark.rank (index n))+↑(total n)=Spark.probe (total n) :=
    (mount n).point (selected n) (initial n i v)
  have z : pin n i u+↑(elapsed n i u)=Spark.probe (total n) :=
    socket (by have := sum n h l;omega) (multiple n i u)
  have := sum n h l;omega

end Rule30.ForwardLoom.Pivot
