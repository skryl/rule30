import Rule30.ForwardLoomBraidBell110LadderClock

namespace Rule30.ForwardLoom.Braid.Bell110Dock.East.Link.Ladder
open Rule30.HiddenTile
open Pulse110 (Phase stored)
open Bell110 (Ready lap)
open Rule30.Packet (Has agree)
open Routing.Op (LeftEq readied)
open Holly.Home (low pulse label rail)
open Rotor.Front.Pair.Compass (stock)

open Rotor.Front.Pair.Compass.Queue
open Fast (Clock)

theorem moved (c : Clock) (r : Int) (t : Nat) (i : Int) :
    Ruler.frame (view c.x r) t i=Ruler.frame c.x t (r+i) := by
  rw [Ruler.frame,Ruler.frame,view_run,view,Int.add_assoc]

theorem startAt (c : Clock) (r : Int) (_h : r≤c.d) :
    ∀i≥c.d-r,Ruler.frame (view c.x r) c.P i=view c.x r i := by
  intro i g
  rw [moved,c.H _ (by omega),view]

/-- Cut the initial data from ray r eastward and mount it at ray 0. -/
def mount (n : Nat) (c : Clock) (r : Int) (h : r≤c.d) (o : c.P%101≠0) :=
  clock n (view c.x r) (c.d-r) c.P c.E (by omega) o (startAt c r h)

variable (n : Nat) (c : Clock) (r : Int) (h : r≤c.d) (o : c.P%101≠0)

theorem installed : (mount n c r h o).x=install n (view c.x r) := rfl

theorem frameAt (t : Nat) (i : Int) (u : r≤i) :
    Ruler.frame (mount n c r h o).x t (i-r)=Ruler.frame c.x t i := by
  rw [installed,causal _ _ _ _ (by omega),moved,show r+(i-r)=i by omega]

theorem rowAt (t : Nat) (i : Int) (u : r≤i) :
    (mount n c r h o).row t (i-r)=c.row t i :=
  frameAt n c r h o (c.P*t) i u

theorem initialAt (i : Int) (u : r≤i) :
    (mount n c r h o).x (i-r)=c.x i := by
  rw [installed,eastward _ _ _ (by omega),view,show r+(i-r)=i by omega]

theorem tapAt (j : Nat) (u : r≤c.tap j) : (mount n c r h o).tap j=c.tap j-r := by
  let a := mount n c r h o
  have g := a.change j
  have w := c.change j
  rcases Int.lt_trichotomy (a.tap j) (c.tap j-r) with l|l|l
  · have z := g.2 _ l
    rw [show a=mount n c r h o from rfl,rowAt _ _ _ _ _ _ _ u,
      initialAt _ _ _ _ _ _ u] at z
    exact (w.1 z).elim
  · exact l
  have y := w.2 (a.tap j+r) (by omega)
  have p : r≤a.tap j+r := by omega
  rw [←rowAt n c r h o _ _ p,←initialAt n c r h o _ p,Int.add_sub_cancel] at y
  exact (g.1 y).elim

theorem binaryTable (k : Nat) :
    Binary.table (mount n c r h o) k (mount n c r h o).x=Binary.table c k c.x := by
  unfold Binary.table
  apply congrArg List.ofFn
  funext i
  change (mount n c r h o).x (c.d-r+↑i.val)=c.x (c.d+↑i.val)
  rw [show c.d-r+↑i.val=c.d+↑i.val-r by omega,initialAt _ _ _ _ _ _ (by omega)]

theorem rawTable (k : Nat) :
    (mount n c r h o).table k (mount n c r h o).x=c.table k c.x := by
  unfold Clock.table
  apply congrArg List.ofFn
  funext i
  change Ruler.frame (mount n c r h o).x (c.P-1) (c.d-r+1+↑i.val)=_
  rw [show c.d-r+1+↑i.val=c.d+1+↑i.val-r by omega,frameAt _ _ _ _ _ _ _ (by omega)]

theorem loadedBinary {p : CTS.Program} (g : Binary.Loaded c p) :
    Binary.Loaded (mount n c r h o) p := (binaryTable n c r h o _).trans g

theorem loadedRaw {p : CTS.Program} (g : c.Loaded p) :
    (mount n c r h o).Loaded p := (rawTable n c r h o _).trans g

theorem enabled {p : CTS.Program} (g : c.Enabled p) :
    (mount n c r h o).Enabled p := (rawTable n c r h o _).trans g

theorem seen : (∃t,alarm (mount n c r h o).x t) ↔
    ∃j,j≤n ∧ probe (board (view c.x r)) j=true := eventually n _

end Rule30.ForwardLoom.Braid.Bell110Dock.East.Link.Ladder
