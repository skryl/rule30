import Rule30.CompassQueueFlareCouple

/-! Put the entire upper ray of a moving Queue from any chosen
tap immediately above the switch. The Queue's header, all taps
down to the chosen one, and their entire future are preserved. -/
namespace Rule30.ForwardLoom.Switch.Couple
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open Ruler (frame)

variable (w : Tape) (b : State) (q : Clock) (k : Nat)

def displacement := q.tap k-cut w
def incoming : Row := fun i => q.x (i+displacement w q k)
def seat := stage w b (incoming w q k)
def edge := q.d-displacement w q k

theorem limits : border w≤cut w ∧ cut w≤edge w q k := by
  constructor
  · have a := order w
    unfold border cut
    omega
  unfold edge displacement Clock.tap
  omega

theorem kept (t : Nat) (i : Int) (h : cut w≤i) :
    frame (seat w b q k) t i=frame q.x t (i+displacement w q k) := by
  rw [seat,Ruler.same (higher w b (incoming w q k)) t i h]
  unfold frame
  have g (s : Nat) (a : Int) :
      run (incoming w q k) s a=run q.x s (a+displacement w q k) := by
    induction s generalizing a with
    | zero => rfl
    | succ s ih =>
      rw [run,run,Rule30.step,Rule30.step,ih,ih,ih]
      congr 2 <;> omega
  rw [g]
  congr 1
  omega

variable {u : Nat} (p : q.P=2^u)

def clock (p : q.P=2^u) : Clock where
  x := seat w b q k
  d := edge w q k
  P := q.P
  E := q.E
  H := by
    intro i hi
    have g := (limits w q k).2
    have z : q.d≤i+displacement w q k := by unfold edge at hi;omega
    rw [kept _ _ _ _ _ _ (by omega),q.H _ z]
    exact (higher w b (incoming w q k) i (by omega)).symm
  B j := (edge w q k-inspect (border w) (2^(u+j))).toNat
  L j := by
    obtain ⟨a,c⟩ := limits w q k
    have g := interior (border w) (2^(u+j))
    rw [p,←Nat.pow_add,show edge w q k-↑(edge w q k-inspect (border w) (2^(u+j))).toNat=
      inspect (border w) (2^(u+j)) by omega]
    exact (wall w b _).changed _

theorem rows (t : Nat) (i : Int) (h : cut w≤i) :
    (clock w b q k p).row t i=q.row t (i+displacement w q k) :=
  kept w b q k _ _ h

theorem taps (j : Nat) (l : j≤k) :
    (clock w b q k p).tap j=q.tap j-displacement w q k := by
  let c := clock w b q k p
  let i := q.tap j-displacement w q k
  have e := c.change j
  have a := q.change j
  have g : cut w≤i := by
    have u : q.tap k≤q.tap j := by
      rcases Nat.lt_or_eq_of_le l with v|v
      · exact Int.le_of_lt (q.decreasing v)
      rw [v];omega
    unfold i displacement
    omega
  change c.tap j=i
  rcases Int.lt_trichotomy (c.tap j) i with v|v|v
  · have s := e.2 _ v
    change (clock w b q k p).row (2^j) i=stage w b (incoming w q k) i at s
    rw [rows _ _ _ _ _ _ _ g,higher _ _ _ _ g,incoming,
      show i+displacement w q k=q.tap j by unfold i;omega] at s
    exact False.elim (a.1 s)
  · exact v
  apply False.elim
  apply e.1
  change (clock w b q k p).row (2^j) (c.tap j)=stage w b (incoming w q k) (c.tap j)
  rw [rows _ _ _ _ _ _ _ (by omega),higher _ _ _ _ (by omega),incoming]
  exact a.2 _ (by unfold i at v;omega)

theorem table (n : Nat) :
    (clock w b q k p).table n (seat w b q k)=q.table n q.x := by
  unfold Clock.table
  congr 1
  funext i
  change frame (seat w b q k) (q.P-1) (edge w q k+1+↑i.val)=_
  have a := (limits w q k).2
  rw [kept _ _ _ _ _ _ (by omega)]
  congr 1
  unfold edge
  omega

end Rule30.ForwardLoom.Switch.Couple
