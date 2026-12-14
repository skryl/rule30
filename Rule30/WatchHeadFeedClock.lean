import Rule30.WatchHeadFeedWindow

/-!
At the first station of each triple, start observing after m waits.
On one branch there is an immediate write. On the other there are
exactly m more waits, followed by a write to the opposite address.
The observation time and physical pair do not depend on the result.
-/
namespace Rule30.HeadFeed
open Ruler (frame add)
open HeadScale (Input)
open HeadRates (shift)
open Quad.Glider.Choice (Machine loop program bus clock waits)

def lag (m : Nat) := 21310*m+2148
def stamp (c : Input) (m : Nat) := arrival c+lag m
def ray (c : Input) (m : Nat) := bus (outlet c) (3*m)-29
def site (m : Nat) : Int := -1415-6488*↑m

def row (c : Input) (m : Nat) := run (initial c []) (stamp c m)
def trial (c : Input) (b : Bool) (m : Nat) :=
  shift (frame (switch c (track c loop) b) (2485+lag m)) (-↑(stamp c m))

theorem empty : program []=loop := by funext i;simp [program]

variable {c : Input} {b : Bool} {x : Row} {t : Nat}

theorem clocked (h : Machine (frame x t) (outlet c) b loop) (m : Nat) :
    Window (frame x (t+lag m)) (ray c m) b m := by
  intro i hi
  have u : m+i≤waits b m := by cases b <;> simp [span,waits] at * <;> omega
  have g := sample ((h.sweep m).1 _ u)
  rw [←add,←add,show t+(clock (3*m)+46*(m+i)+34)=t+lag m+46*i by
      unfold lag clock;omega,
    show (m+i==waits b m)=(i==span b m) by
      rw [Bool.eq_iff_iff,beq_iff_eq,beq_iff_eq]
      cases b <;> simp [span,waits] <;> omega] at g
  rw [←add]
  exact g

variable (c : Input)

theorem positions (m : Nat) :
    stamp c m=8176+2048*(c.v/2)+21310*m ∧ ray c m+↑(stamp c m)=site m := by
  have p := place c
  constructor
  · simp [stamp,arrival,meeting,lag,Input.gate,Input.low,HeadCascade.flight,HeadCascade.base]
    omega
  unfold ray bus Quad.Glider.Choice.site stamp site lag
  omega

theorem loop_start (order : c.low≤c.high) (arm : c.k=true) :
    Machine (frame (initial c []) (arrival c)) (outlet c) c.equal loop := by
  rw [initial,empty]
  exact decision c loop order arm

theorem observe (order : c.low≤c.high) (arm : c.k=true) (m : Nat) :
    Window (row c m) (site m) c.equal m := by
  have w : Window (shift (row c m) (stamp c m)) (ray c m) c.equal m :=
    clocked (loop_start c order arm) m
  rw [←(positions c m).2]
  exact w.slide

theorem experiment (order : c.low≤c.high) (arm : c.k=true) (b : Bool) (m : Nat) :
    Window (trial c b m) (site m) b m := by
  have w := clocked (diverted c loop order arm b) m
  have e : shift (trial c b m) (stamp c m)=
      frame (switch c (track c loop) b) (2485+lag m) := by
    funext i
    rw [trial,shift,shift,show i+↑(stamp c m)+ -↑(stamp c m)=i by omega]
  rw [←e] at w
  rw [←(positions c m).2]
  exact w.slide

theorem stable (b : Bool) (m : Nat) (i : Int) (h : c.base+↑(stamp c m)≤i) :
    trial c b m i=row c m i := by
  rw [trial,shift,unchanged _ _ _ _ _ (by omega),row,initial,empty,
    show meeting c+(2485+lag m)=stamp c m by unfold stamp arrival;omega,
    frame,show i+ -↑(stamp c m)+↑(stamp c m)=i by omega]
  rfl

end Rule30.HeadFeed
