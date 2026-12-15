import Rule30.ForwardLoomCadenceBoard

/-! The old panel can read the entire raw input at the translated
start. Clock rebasing preserves both the literal production table
and every calibrated empty cell through the horizon. -/
namespace Rule30.ForwardLoom.Cadence
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue.Fast (Clock precision comparison)
open Rotor.Front.Pair.Compass.Queue (launch)
open Rotor.Front.Pair.Compass.Pulse (Word)
open Spark (Mount Local rank tap empty)
open Spark.Source (program)

variable (n : Nat) (u v : Word)

def wait (c : Clock) (t e : Nat) : Clock := { Focus.age c t with E := e }

theorem loadedWait (c : Clock) (t e : Nat) {p : CTS.Program} (h : c.Loaded p) :
    (wait c t e).Loaded p := Focus.agedLoaded c t h

theorem tapWait (c : Clock) (t e k : Nat) : (wait c t e).tap k=c.tap k :=
  Focus.location c t k

theorem rowWait (c : Clock) (t e k : Nat) : (wait c t e).row k=c.row (t+k) :=
  Focus.aged c t k

def reader := (mount n).clock (selected n) (initial n v)
def clock : Clock := wait (reader n v) (delay u) (initial n v+delay u)

theorem loadedBase : (reader n v).Loaded program :=
  ((mount n).saved (selected n) (initial n v)
    (Rotor.Front.Pair.Compass.Queue.Fast.shape program).sum).trans
    (Spark.header (Focus.literal program) empty (index n+1))

theorem literal : (clock n u v).Loaded program :=
  loadedWait (reader n v) (delay u) (initial n v+delay u) (loadedBase n v)

theorem rateBase : (reader n v).P=period n := by
  rw [reader,Mount.rateAt]
  change (panel n).P*rate n=_
  rw [dyadic];rfl

theorem pace : (clock n u v).P=period n := rateBase n v

theorem built : board n u v=(reader n v).row (delay u) := by
  rw [Clock.row,rateBase];rfl

theorem wrapped : board n u v=(clock n u v).x := built n u v

theorem tapAt (k : Nat) : (clock n u v).tap k=(reader n v).tap k :=
  tapWait (reader n v) (delay u) (initial n v+delay u) k

theorem rowAt (d : Nat) : (clock n u v).row d=(reader n v).row (delay u+d) :=
  rowWait (reader n v) (delay u) (initial n v+delay u) d

theorem origin (h : u.length=span n) : (clock n u v).E=launch 0 (u++v) := start n h v

theorem original (h : u.length=span n) (w : Word) (l : w.length≤size n) :
    let q := mount n
    (q.ref0 (selected n)).parse (q.view (board n u v)) 0 w=true ↔ u++v=w := by
  have a : precision 0 w≤rank (mount n).command := by
    change precision 0 w≤rank (index n)
    have := margin n
    unfold precision rank;omega
  dsimp only
  rw [built,reader,(mount n).parse _ _ _ _ _ a,start n h v]
  exact comparison ..

theorem light {i : Nat} (l : i≤index n) : Local empty (clock n u v) i := by
  let q := mount n
  have h := q.light (selected n) (initial n v+delay u) (show i≤q.command from l) (prepared n l)
  apply h.transport (a:=clock n u v) rfl
  intro d
  have p : rank i≤rank q.command := by change rank i≤rank (index n);unfold rank;omega
  have z : Spark.ray q.t≤q.ref.tap (rank i)-q.shift := by
    unfold Mount.shift
    rcases Nat.lt_or_eq_of_le p with f|f
    · have := q.ref.decreasing f;omega
    rw [f];omega
  rw [tap,tap,tapAt,rowAt]
  unfold reader
  change ((q.clock (selected n) (initial n v)).row (delay u+d)) ((q.clock (selected n) (initial n v)).tap (rank i))=_
  rw [q.notch _ _ _ p,q.notch _ _ _ p,q.traced _ _ _ _ z,q.traced _ _ _ _ z,Nat.add_assoc]

theorem position (h : u.length=span n) :
    tap (clock n u v) (index n)+↑(ticks n u)=pin n u := by
  rw [tap,tapAt]
  have g : (reader n v).tap (rank (index n))+↑(total n)=Spark.probe (total n) :=
    (mount n).point (selected n) (initial n v)
  have z : pin n u+↑(elapsed n u)=Spark.probe (total n) :=
    socket (by have := sum n h;omega) (multiple n u)
  have := sum n h;omega

end Rule30.ForwardLoom.Cadence
