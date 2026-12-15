import Rule30.TwoReachRaceRelayChain

/-!
Each operand change is measured from raw sites of one run. Invert only
the decision bit, then compare the three bank writes and final borrow.
-/
namespace Rule30.Two.Reach.Race.Timed.Relay.Chain
open Feedback.Five
open Stationary (base write)

def low (d : Chain) (x : Row) (e : Bool) := Stationary.value d.a (d.first x e)
def center (d : Chain) (x : Row) (e : Bool) := updated d.b d.n (d.middle x e)
def high (d : Chain) (x : Row) (e : Bool) := Stationary.value d.c (d.last x e)

variable {d : Chain} {x : Row} {e : Bool}

theorem Trace.lower (g : d.Trace x e) :
    d.low x e+(d.request x e).toNat=d.a.a+base d.a*(d.middle x e 0).toNat := by
  have h := write g.low
  rw [g.gate,Bool.not_not] at h
  exact h

theorem Trace.middle (g : d.Trace x e) :
    d.center x e+4^(d.b.width+1)*(d.last x e 0).toNat=
      d.b.value+(!(d.middle x e 0)).toNat := g.meter.write

theorem Trace.upper (g : d.Trace x e) :
    d.high x e+(!(d.last x e 0)).toNat=d.c.a+base d.c*(d.out x e 0).toNat := write g.high

theorem Trace.pulse (g : d.Trace x e) :
    Ruler.frame (Arrival.inlet (enter d.n (d.middle x e))) 5911 200=
      (!(d.middle x e 0)) ∧
    enter d.n (d.middle x e) 3=(!(d.middle x e 0)) :=
  ⟨g.meter.2.2.1,g.meter.zero.symm.trans g.meter.2.2.1⟩

private theorem ample (w : Nat) : 1<4^(w+1) := by
  have p : 0<4^w := Nat.pow_pos (by decide)
  rw [Nat.pow_succ];omega

private theorem minus {k v l m : Nat} {p q a b : Bool} (large : 1<k)
    (h : l+p.toNat=v+k*a.toNat) (g : m+q.toNat=v+k*b.toNat)
    (same : p=q → a=b) : l≠m ↔ p≠q := by
  cases p <;> cases q <;> cases a <;> cases b <;> simp at h g same ⊢ <;> omega

private theorem plus {k v l m : Nat} {p q a b : Bool} (large : 1<k)
    (h : l+k*a.toNat=v+p.toNat) (g : m+k*b.toNat=v+q.toNat)
    (same : p=q → a=b) : l≠m ↔ p≠q := by
  cases p <;> cases q <;> cases a <;> cases b <;> simp at h g same ⊢ <;> omega

theorem compare {y : Row} {f : Bool} (a : d.Trace x e) (b : d.Trace y f)
    (neq : d.request x e≠d.request y f) :
    d.low y f≠d.low x e ∧
    (d.center y f≠d.center x e ↔ d.a.a=0) ∧
    (d.high y f≠d.high x e ↔ d.a.a=0 ∧ wrap d.b=true) ∧
    (d.out y f 0≠d.out x e 0 ↔ d.a.a=0 ∧ wrap d.b=true ∧ d.c.a=0) := by
  have low := minus (k:=base d.a) (ample _) b.lower a.lower
    (fun h => by rw [a.borrow,b.borrow,h])
  have mid := plus (ample _) b.middle a.middle
    (fun h => by rw [a.carry,b.carry,h])
  have high := minus (k:=base d.c) (ample _) b.upper a.upper
    (fun h => by rw [a.result,b.result,h])
  rw [low,mid,high,a.result,b.result,a.carry,b.carry,a.borrow,b.borrow]
  cases p : d.request x e <;> cases q : d.request y f <;>
    simp [p,q] at neq <;> cases wrap d.b <;>
    by_cases u : d.a.a=0 <;> by_cases v : d.c.a=0 <;> simp [u,v]

theorem response (a : d.Trace x false) (b : d.Trace x true) :
    d.low x true≠d.low x false ∧
    (d.center x true≠d.center x false ↔ d.a.a=0) ∧
    (d.high x true≠d.high x false ↔ d.a.a=0 ∧ wrap d.b=true) ∧
    (d.out x true 0≠d.out x false 0 ↔ d.a.a=0 ∧ wrap d.b=true ∧ d.c.a=0) := by
  apply compare a b
  rw [a.read,b.read]
  cases d.r.issue (x 0) <;> decide

theorem out_natural (d : Chain) (x : Row) :
    d.out x false=Guarded.after x d.time (d.span 0) := by
  rw [out,last,middle,first,Router.aligned,Guarded.Tile.exit,Guarded.Tile.exit,
    Guarded.Tile.exit,Guarded.after_after,Guarded.after_after,Guarded.after_after]
  unfold time span
  simp only [Nat.add_assoc,Nat.add_zero]
  rfl

theorem out_actual (d : Chain) (x : Row) (e : Bool) (j : Int) :
    d.out x e j=run (Motion.test d.r x e) (d.time-13*d.r.turns)
      (j+(d.time:Int)-d.span 0) := by
  have h : Port.probe (d.r.gate x) e=(fun j => Motion.test d.r x e (j-6*(d.r.turns:Int))) := by
    funext i
    cases e <;> simp [Port.probe,Router.gate,Recurrent.frame,Motion.test,Motion.date,
      Motion.site,Recurrent.toggle,show i-6*(d.r.turns:Int)=2-6*(d.r.turns:Int) ↔ i=2 by omega]
  rw [out,last,middle,first,Router.exit,Port.exit,Guarded.Tile.exit,Guarded.Tile.exit,
    Guarded.Tile.exit,Guarded.after_after,Guarded.after_after,Guarded.after_after,h]
  change Guarded.after _ (3+(d.a.ticks+(ticks d.b d.n+d.c.ticks)))
    (2+(d.a.cells+(cells d.b d.n+d.c.cells))) j=_
  rw [Guarded.after,Rotor.Front.shift,Ruler.frame,Recurrent.translate]
  rw [show d.time-13*d.r.turns=3+(d.a.ticks+(ticks d.b d.n+d.c.ticks)) by
    unfold time Router.ticks;omega]
  congr 1
  unfold time span Router.ticks Router.cells
  omega

end Rule30.Two.Reach.Race.Timed.Relay.Chain
