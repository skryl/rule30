import Rule30.HiddenTileAshLoop
import Rule30.HiddenTileMapleChain

/-! Every turn begins with an ordinary seven-tick lookup. A complete
Queue job then fills the same physical aperture. Its generated bit
is returned to the same selector site as the next lookup. -/
namespace Rule30.HiddenTile.Oak
open Two.Feedback.Five
open Routing.Op (LeftEq Pins)
open Fir (view)
open Difference.Pivot.Port (Card paint Prepared tone)
open Ash (period)

abbrev Menu := Nat → Card
def front (x : Row) := view (run x 7) (-7)
def window (x : Row) := Ash.tape (front x)
def out (x : Row) := Ash.east (front x)
def cover (c : Card) (y : Row) := paint 0 c (view (Ash.prepare y) 7)

variable {x y : Row} {c : Card} {k : Nat}

theorem pins (h : Pins x k y) : Pins (cover c x) (21664+k) (cover c y) := by
  intro i l _
  rw [cover,cover,paint,paint]
  split
  · apply Birch.sameUnder _ _ _ _ (by omega)
    intro u a b
    exact Ash.pins h (7+u) (by omega) (by omega)
  rfl

theorem menu (h : LeftEq x (cover c y)) :
    Prepared x 0 (x 0) c (view (Ash.prepare y) 7) := ⟨rfl,h⟩

theorem launch (h : LeftEq x (cover c y)) :
    LeftEq (front x) (Ash.prepare y) ∧ front x 0=c.use (x 0) := by
  have p := (menu h).next
  refine ⟨?_,p.1⟩
  intro i hi
  rw [front,view,p.2 _ (by omega),view,show (7:Int)+(-7+i)=i by omega]

theorem emitted (h : LeftEq x (cover c y)) :
    LeftEq (out x) y ∧ out x 0=(!(c.use (x 0))) ∧ out x 1=true := by
  have p := Ash.output (launch h).1
  rwa [(launch h).2] at p

theorem raw (h : LeftEq x (cover c y)) : Spruce.Window (window x) (c.use (x 0)) := by
  rw [←(launch h).2]
  exact (Ash.ready (launch h).1).window

theorem out_eq (x : Row) : out x=view (run x 12967) (-8697) := by
  funext i
  rw [out,Ash.east,front,Fir.view_run,←run_add,view,view,view]
  congr 1;omega

def job (c : Card) : Guarded.Tile where
  ticks := 12967
  cells := 21664
  pos := by decide
  act := fun s => !(c.use s)
  make := cover c
  Observed x := Spruce.Window (window x) (c.use (x 0))
  preserve := pins
  send := by
    intro x y h _
    have eq : Guarded.after x 12967 21664=out x := by
      funext i
      rw [Guarded.after,Rotor.Front.shift,Ruler.frame,out_eq,view]
      congr 1;omega
    dsimp only
    unfold Guarded.after at eq
    rw [eq]
    exact ⟨raw h,emitted h⟩

def drive := (Ash.command true).tile
def turn (c : Card) := Guarded.block (job c) [drive]

theorem duration : drive.ticks=140037 ∧ drive.cells=131340 := by
  change Rearm.duration 1 598=140037 ∧ 5420+116352*1+16*598=131340
  unfold Rearm.duration Rearm.opening
  omega

theorem size (c : Card) : (turn c).ticks=period ∧ (turn c).cells=period := by
  change 12967+(drive.ticks+0)=period ∧ 21664+(drive.cells+0)=period
  rw [duration.1,duration.2]
  exact ⟨rfl,rfl⟩

theorem action (q : Bool) : drive.act q=(!q) := by
  change (Ash.command true).apply q=(!q)
  rw [Rearm.Command.apply]
  cases q <;> rfl

theorem use (c : Card) (q : Bool) : (turn c).act q=c.use q := by
  change drive.act (!(c.use q))=c.use q
  rw [action,Bool.not_not]

end Rule30.HiddenTile.Oak
