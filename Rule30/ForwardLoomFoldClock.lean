import Rule30.ForwardLoomFoldBoard

/-! The two phase translations differ from the original input
launch by exactly one common dyadic period. A single raw reader at
age zero recovers both operands and all of the prefix bits. -/
namespace Rule30.ForwardLoom.Fold
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue.Fast (Clock precision comparison)
open Rotor.Front.Pair.Compass.Queue (launch)
open Rotor.Front.Pair.Compass.Pulse (Word)
open Spark (Mount Local tap empty)
open Spark.Source (program)
open Cadence (wait tapWait rowWait loadedWait socket)

variable (n : Nat) (word : Word)

def reader := (mount n).clock (selected n) (initial n word)
def clock := wait (reader n word) (delay n word) (launch 0 word)

theorem loadedBase : (reader n word).Loaded program :=
  ((mount n).saved (selected n) (initial n word)
    (Rotor.Front.Pair.Compass.Queue.Fast.shape program).sum).trans
    (Spark.header (Focus.literal program) empty (index n+1))

theorem literal : (clock n word).Loaded program :=
  loadedWait (reader n word) (delay n word) (launch 0 word) (loadedBase n word)

theorem rateBase : (reader n word).P=period n := by
  rw [reader,Mount.rateAt]
  change (panel n).P*rate n=_
  rw [power];rfl

theorem pace : (clock n word).P=period n := rateBase n word

theorem built : board n word=(reader n word).row (delay n word) := by
  rw [Clock.row,rateBase];rfl

theorem wrapped : board n word=(clock n word).x := built n word

theorem tapAt (k : Nat) : (clock n word).tap k=(reader n word).tap k :=
  tapWait (reader n word) (delay n word) (launch 0 word) k

theorem rowAt (d : Nat) : (clock n word).row d=(reader n word).row (delay n word+d) :=
  rowWait (reader n word) (delay n word) (launch 0 word) d

theorem original (h : word.length=size n) (l : 0<n) (w : Word) (e : w.length≤size n) :
    let q := mount n
    (q.ref0 (selected n)).parse (q.view (board n word)) 0 w=true ↔ word=w := by
  have a : precision 0 w≤Spark.rank (index n) := by
    have := margin n l
    unfold precision Spark.rank;omega
  have b : 2^(precision 0 w)∣cycle n := Nat.pow_dvd_pow 2 (by unfold Spark.rank at a;omega)
  dsimp only
  rw [built,reader,(mount n).parse _ _ _ _ _ a,aligned n l h,
    Nat.add_mod,Nat.mod_eq_zero_of_dvd b,Nat.zero_add,Nat.mod_mod]
  exact comparison ..

theorem light (h : word.length=size n) (l : 0<n) {k : Nat} (a : k≤index n) :
    Local empty (clock n word) k := by
  let q := mount n
  have g := q.light (selected n) (launch 0 word) (show k≤q.command from a) (prepared n a)
  apply g.transport (a:=clock n word) rfl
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
  change (q.clock (selected n) (initial n word)).row (delay n word+d)
    ((q.clock (selected n) (initial n word)).tap (Spark.rank k))=_
  rw [q.notch _ _ _ p,q.notch _ _ _ p,q.traced _ _ _ _ z,q.traced _ _ _ _ z,
    Int.sub_add_cancel,←Nat.add_assoc,aligned n l h,Nat.add_assoc,Nat.add_comm (cycle n),cycle]
  let c := Lens.stretch q.ref (selected n) 0
  have r : c.tap (3*index n+4)<q.ref.tap (Spark.rank k) := by
    rw [show c.tap _=q.ref.tap _ from Lens.tap ..]
    exact q.ref.decreasing (by unfold Spark.rank;omega)
  simpa only [Nat.mul_one] using c.periodic (launch 0 word+d) _ 1 _ r

theorem position (h : word.length=size n) (l : 0<n) :
    tap (clock n word) (index n)+↑(ticks n word)=pin n word := by
  rw [tap,tapAt]
  have g : (reader n word).tap (Spark.rank (index n))+↑(limitTime n)=Spark.probe (limitTime n) :=
    (mount n).point (selected n) (initial n word)
  have z : pin n word+↑(elapsed n word)=Spark.probe (limitTime n) :=
    socket (by have := sum n l h;omega) (multiple n word)
  have := sum n l h;omega

end Rule30.ForwardLoom.Fold
