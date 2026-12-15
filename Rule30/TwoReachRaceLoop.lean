import Rule30.TwoReachRaceDecision

/-!
Stationary recurrence. Each cycle reads the previous borrow with a
finite packet program, makes a new decision and conditionally decrements
a supplied arithmetic operand. The first borrow also controls the growth
interval. Padding returns the second borrow to the very same site.
-/
namespace Rule30.Two.Reach.Race
open Feedback.Five
open Routing.Op (LeftEq)

structure Machine where
  r : Router
  d : Stationary.Loop
  room : 6*r.turns≤d.pad+1

namespace Machine

def tuned (r : Router) (a b n m : Nat) : Machine :=
  let k := Feedback.Five.Joint.width a
  let l := Feedback.Five.Joint.width b
  let v := (8*(k+l)+120*(m+1)+6*r.turns-(1045+12928*n)+12927)/12928
  have hi : 6*r.turns≥1 := by unfold Router.turns;omega
  let d : Stationary.Loop :=
    ⟨⟨n,k,a,Feedback.Five.Joint.width_ok _⟩,⟨v,l,b,Feedback.Five.Joint.width_ok _⟩,m+1,
      by omega,by change 8*(k+l)+120*(m+1)≤1044+12928*(n+v);omega⟩
  ⟨r,d,by change 6*r.turns≤1044+12928*(n+v)-(8*(k+l)+120*(m+1))+1;omega⟩

def pad (w : Machine) := w.d.pad+1-6*w.r.turns
def period (w : Machine) := w.d.period+7*w.r.turns+4
def body (w : Machine) :=
  w.d.a.tile :: w.d.mid :: w.d.b.tile :: Guarded.delay w.pad
def tile (w : Machine) := Guarded.block w.r.tile w.body
def input (w : Machine) := Guarded.constant w.tile
def Ready (w : Machine) := Guarded.Ready w.tile
def stage (w : Machine) (x : Row) (e : Bool) := w.r.exit x e
def finish (w : Machine) (x : Row) (e : Bool) :=
  Guarded.after (w.stage x e) (Guarded.ticks w.body) (Guarded.cells w.body)

theorem ticks (w : Machine) : w.r.ticks+Guarded.ticks w.body=w.period := by
  rw [body,Guarded.ticks,Guarded.ticks,Guarded.ticks,Guarded.delay.ticks]
  change w.r.ticks+(w.d.a.ticks+(82+820*w.d.m+(w.d.b.ticks+w.pad)))=_
  have h := w.room
  have g := w.d.room
  unfold pad Stationary.Loop.pad at *
  unfold Rearm.Command.ticks Rearm.duration Rearm.opening period Stationary.Loop.period Router.ticks
  omega

theorem cells (w : Machine) : w.r.cells+Guarded.cells w.body=w.period := by
  rw [body,Guarded.cells,Guarded.cells,Guarded.cells,Guarded.delay.cells]
  change w.r.cells+(w.d.a.cells+(144+940*w.d.m+(w.d.b.cells+2*w.pad)))=_
  have h := w.room
  have g := w.d.room
  unfold pad Stationary.Loop.pad at *
  unfold Rearm.Command.cells period Stationary.Loop.period Router.cells
  omega

theorem regular (w : Machine) (x : Row) : w.finish x false=run x w.period := by
  rw [finish,stage,Router.aligned,Guarded.after_after,w.ticks,w.cells]
  funext i
  rw [Guarded.after,Rotor.Front.shift,Ruler.frame,show i+ -↑w.period+↑w.period=i by omega]

theorem adjusted (w : Machine) (x : Row) (e : Bool) (j : Int) :
    w.finish x e j=
      run (Port.probe (w.r.gate x) e) (w.period-13*w.r.turns) (j+6*(w.r.turns:Int)) := by
  have a := w.ticks
  have b := w.cells
  unfold Router.ticks at a
  unfold Router.cells at b
  rw [finish,stage,Router.exit,Port.exit,Guarded.after_after,Guarded.after,Rotor.Front.shift,
    Ruler.frame,show 3+Guarded.ticks w.body=w.period-13*w.r.turns by omega]
  congr 1
  omega

theorem ready (w : Machine) (q : Bool) (i : Nat) :
    w.Ready (run (w.input q) (w.period*i)) :=
  (Guarded.start w.tile q).live w.ticks w.cells i

theorem periodic (w : Machine) :
    ∃ a p : Nat, 0<p ∧ a+p≤2^(2*w.period) ∧
      ∀ q j, j< -(w.period:Int)-a → w.input q (j-p)=w.input q j := by
  have h := Guarded.bounded w.tile
  rw [Guarded.span,show w.tile.cells=w.period from w.cells,show w.tile.ticks=w.period from w.ticks,
    Nat.max_eq_right (by omega)] at h
  exact h

theorem single (w : Machine) (j : Int) : w.input false j≠w.input true j ↔ j=0 :=
  Guarded.single _ _

theorem blank (w : Machine) (q : Bool) (j : Int) (g : 1<j) : w.input q j=false := by
  rw [input,Guarded.constant,Guarded.seed,if_neg (by omega),if_neg (by omega),
    decide_eq_false (by omega)]

theorem act (w : Machine) (q : Bool) :
    Guarded.compute w.body q=(!q && decide (w.d.a.a=0) && decide (w.d.b.a=0)) := by
  rw [body,Guarded.compute,Guarded.compute,Guarded.compute,Guarded.delay.compute]
  change w.d.b.apply (!(w.d.a.apply q))=_
  simp [Rearm.Command.apply]

variable {w : Machine} {x : Row}

theorem run_body (g : w.Ready x) (e : Bool) :
    w.r.Seen x ∧ w.stage x e 0=(!(w.r.issue (x 0) ^^ e)) ∧
      Guarded.Valid (w.stage x e) w.body ∧ w.Ready (w.finish x e) ∧
      w.finish x e 0=Guarded.compute w.body (w.stage x e 0) := by
  let p : Guarded.Stream := fun _ => w.tile
  have b := Guarded.supply p 0
  rw [Guarded.repeated (p:=p) (i:=0) (k:=1) (fun _ _ => rfl)] at b
  have t : LeftEq x (w.r.tape (Guarded.compile w.body (Guarded.tape p 0))) := g.1.trans b
  obtain ⟨s,l,a,h⟩ := Router.send t e
  obtain ⟨v,u,r,z⟩ := Guarded.go w.body l h
  exact ⟨s,a,v,⟨u,z⟩,r⟩

end Machine
end Rule30.Two.Reach.Race
