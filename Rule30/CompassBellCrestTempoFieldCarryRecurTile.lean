import Rule30.CompassBellCrestTempoFieldCarryRecur

/-! With westward compensation the existing eastbound return
lands at the exact original cell. No Queue window is repositioned. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Recur
open Pulse (Word)
open Rule30.HiddenTile
open Two.Feedback.Five
open Routing.Op (LeftEq Pins)
open Fir (view)

def coast (y : Row) := Guarded.compile (Guarded.delay 7514) y
def cover (b : Bool) (y : Row) := load b (coast y)
def out (x : Row) := view (run x 9184) (-8697)
def Guard (x y : Row) (a : Bool) := LeftEq x y ∧ x 0=(!a) ∧ x 1=true
def period := 149221

variable {x y : Row} {k : Nat} {a b : Bool}

theorem pins (h : Pins x k y) : Pins (cover b x) (17881+k) (cover b y) := by
  have p := Guarded.compile.preserve (Guarded.delay 7514) h
  rw [Guarded.delay.cells] at p
  have r := preserve (b:=b) p
  rw [show 2853+(2*7514+k)=17881+k by omega] at r
  exact r

theorem dispatch (g : Guard x (coast y) a) :
    Guard (view (run x 7514) (-7514)) y a := by
  obtain ⟨_,p,q,r⟩ := Guarded.go (Guarded.delay 7514) g.1 g.2.2
  rw [Guarded.delay.ticks,Guarded.delay.cells] at p q r
  rw [Guarded.delay.compute,g.2.1] at q
  have e : Guarded.after x 7514 (2*7514)=view (run x 7514) (-7514) := by
    funext i
    rw [Guarded.after,Rotor.Front.shift,Ruler.frame,view]
    exact congrArg (run x 7514) (by omega)
  rw [e] at p q r
  exact ⟨p,q,r⟩

theorem emitted (h : LeftEq x (cover b y)) : Guard (out x) y (result (x 0) b) := by
  have g := dispatch (x:=exitAt x) (y:=y) (a:=result (x 0) b) (transmitted h)
  have e : view (run (exitAt x) 7514) (-7514)=out x := by
    funext i
    rw [exitAt,Fir.view_run,←run_add,out,view,view,view]
    congr 1;omega
  rwa [e] at g

def job (b : Bool) : Guarded.Tile where
  ticks := 9184
  cells := 17881
  pos := by decide
  act := fun a => !(result a b)
  make := cover b
  Observed x := Contacts (run x 1100) (-1100) (x 0) b
  preserve := pins
  send := by
    intro x y h _
    have eq : Guarded.after x 9184 17881=out x := by
      funext i
      rw [Guarded.after,Rotor.Front.shift,Ruler.frame,out,view]
      congr 1;omega
    dsimp only
    unfold Guarded.after at eq
    rw [eq]
    exact ⟨(start h).contacts,emitted h⟩

def turn (b : Bool) := Guarded.block (job b) [Oak.drive]

theorem duration (b : Bool) : (turn b).ticks=period ∧ (turn b).cells=period := by
  change 9184+(Oak.drive.ticks+0)=period ∧ 17881+(Oak.drive.cells+0)=period
  rw [Oak.duration.1,Oak.duration.2]
  exact ⟨rfl,rfl⟩

theorem action (a b : Bool) : (turn b).act a=result a b := by
  change Oak.drive.act (!(result a b))=_
  rw [Oak.action,Bool.not_not]

theorem home (x : Row) : Oak.drive.exit (out x)=run x period := by
  funext i
  rw [Guarded.Tile.exit,Guarded.after,Rotor.Front.shift,Ruler.frame,
    Oak.duration.1,Oak.duration.2,out,Fir.view_run,view,←run_add]
  congr 1;omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Recur
