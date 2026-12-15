import Rule30.CompassQueueFlareKeyToggle
import Rule30.CompassQueueFastRaw

/-! Attach a key to any chosen strobe and address of a dyadic
moving Queue. The entire upper ray from the real head tap is kept
at every tick. All taps of the modified clock remain available. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Focus
open Fast (Clock)
open Ruler (frame)

variable (c : Clock) (n j : Nat)

def station (t : Nat) := 10+8*t
def pos := Key.tap (station (c.P*n))-↑(c.P*n:Nat)
def shift := c.tap (j+1)-pos c n
def incoming : Row := fun i => c.x (i+shift c n j)
def board := Key.load (incoming c n j) (c.P*n) (station (c.P*n)) (Key.polarity c j)
def edge := c.d-shift c n j

theorem opening : Key.Open (run (board c n j) (c.P*n)) (station (c.P*n)) (Key.polarity c j) :=
  Key.opens ..

theorem base : Base (board c n j) (site 0) 47 := by
  apply Key.exterior (opening c n j)
  · unfold station Key.address gate;omega
  unfold station;omega

theorem moved (t : Nat) (i : Int) :
    run (incoming c n j) t i=run c.x t (i+shift c n j) := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    rw [run,run,Rule30.step,Rule30.step,ih,ih,ih]
    congr 2 <;> omega

theorem retained (t : Nat) (i : Int) (h : pos c n+↑t≤i) :
    run (board c n j) t i=run c.x t (i+shift c n j) := by
  rw [board,Key.saved _ _ _ _ _ _ h,moved]

theorem kept (t : Nat) (i : Int) (h : pos c n≤i) :
    frame (board c n j) t i=frame c.x t (i+shift c n j) := by
  rw [frame,frame,retained _ _ _ _ _ (by omega)]
  congr 1
  omega

theorem before (i : Int) (h : pos c n≤i) :
    board c n j i=c.x (i+shift c n j) :=
  retained c n j 0 i (by omega)

theorem order : site 0≤pos c n ∧ pos c n≤edge c n j := by
  constructor
  · unfold pos station Key.tap Key.address gate site;omega
  unfold edge shift Clock.tap
  omega

def clock (k : Nat) (h : c.P=2^k) : Clock where
  x := board c n j
  d := edge c n j
  P := c.P
  E := c.E
  H := by
    intro i hi
    have g := (order c n j).2
    rw [kept _ _ _ _ _ (by omega),before _ _ _ _ (by omega),c.H _ (by unfold edge at hi;omega)]
  B u := (edge c n j-inspect (site 0) (2^(k+u))).toNat
  L u := by
    have s := interior (site 0) (2^(k+u))
    obtain ⟨a,b⟩ := order c n j
    rw [h,←Nat.pow_add,
      show edge c n j-↑(edge c n j-inspect (site 0) (2^(k+u))).toNat=
        inspect (site 0) (2^(k+u)) by omega]
    exact (base c n j).changed _

variable {c : Clock} {k : Nat} (h : c.P=2^k)

theorem rows (u : Nat) (i : Int) (g : pos c n≤i) :
    (clock c n j k h).row u i=c.row u (i+shift c n j) :=
  kept c n j (c.P*u) i g

theorem tap (u : Nat) (l : u≤j+1) :
    (clock c n j k h).tap u=c.tap u-shift c n j := by
  let q := clock c n j k h
  let i := c.tap u-shift c n j
  have a := c.change u
  have e := q.change u
  have g : pos c n≤i := by
    have b : c.tap (j+1)≤c.tap u := by
      rcases Nat.lt_or_eq_of_le l with w|w
      · exact Int.le_of_lt (c.decreasing w)
      rw [w];omega
    unfold i shift
    omega
  change q.tap u=i
  rcases Int.lt_trichotomy (q.tap u) i with v|v|v
  · have s := e.2 _ v
    change (clock c n j k h).row (2^u) i=board c n j i at s
    rw [rows n j h _ _ g,before _ _ _ _ g,show i+shift c n j=c.tap u by unfold i;omega] at s
    exact False.elim (a.1 s)
  · exact v
  apply False.elim
  apply e.1
  change (clock c n j k h).row (2^u) (q.tap u)=board c n j (q.tap u)
  rw [rows n j h _ _ (by omega),before _ _ _ _ (by omega)]
  exact a.2 _ (by unfold i at v;omega)

theorem selected : (clock c n j k h).tap (j+1)=pos c n := by
  rw [tap n j h _ (by omega),shift];omega

theorem table (w : Nat) :
    (clock c n j k h).table w (board c n j)=c.table w c.x := by
  unfold Clock.table
  congr 1
  funext i
  change frame (board c n j) (c.P-1) (edge c n j+1+↑i.val)=_
  have s := (order c n j).2
  rw [kept _ _ _ _ _ (by omega)]
  congr 1
  unfold edge
  omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Focus
