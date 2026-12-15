import Rule30.TwoFiveVelocityLoop

/-! The two physically written magnitudes form a conditional
decrement, with the final borrow on the original absolute site.
The physical growth and the arithmetic traces are inside one return. -/
namespace Rule30.Two.Feedback.Five.Stationary
open Rotor.Front (shift)
open Rotor.Front.Pair.Compass
open Rotor.Front.Pair.Compass.DoubleTape.Receiver.Socket
open Rotor.Front.Pair.Compass.DoubleTape.Direction.Cascade (mirrored)

def base (a : Rearm.Command) := 4^(a.k+1)
def value (a : Rearm.Command) (x : Row) :=
  mirrored (Transfer.closing (Rearm.inlet (Rearm.align x a) a.count) a.k) (a.k+1)

def Loop.first (d : Loop) (x : Row) := d.a.tile.exit x
def Loop.second (d : Loop) (x : Row) := d.mid.exit (d.first x)
def Loop.mark (d : Loop) (x : Row) := checkpoint (Velocity.head (d.first x))
def Loop.initial (d : Loop) := d.a.a + base d.a*d.b.a
def Loop.final (d : Loop) (x : Row) :=
  value d.a x + base d.a*value d.b (d.second x)

variable {d : Loop} {x : Row}

theorem write {a : Rearm.Command} (h : Rearm.Step (Rearm.align x a) a) :
    value a x+(!x 0).toNat=a.a+base a*(a.tile.exit x 0).toNat := by
  have e : a.tile.exit x 0=Rearm.port (Rearm.align x a) a := by
    change shift (Ruler.frame x a.ticks) (-(a.cells:Int)) 0=_
    rw [←Rearm.shift_next,Rearm.next,shift,Int.zero_add]
    rfl
  rw [e]
  have r := h.after
  rw [show Rearm.align x a (Rearm.pin a.count)=x 0 by
    rw [Rearm.align,shift];congr 1;omega] at r
  exact r

structure Trace (d : Loop) (x : Row) : Prop where
  start : x 1=true
  low : Rearm.Step (Rearm.align x d.a) d.a
  first : d.first x 0=d.a.apply (x 0)
  growth : ∀ i, 0<i → i≤d.m →
    Record (Velocity.magnitude (d.first x 0) i) (d.mark x i)
  second : d.second x 0=(!d.first x 0)
  high : Rearm.Step (Rearm.align (d.second x) d.b) d.b
  ret : run x d.period 0=d.b.tile.exit (d.second x) 0
  result : run x d.period 0=(!x 0 && decide (d.a.a=0) && decide (d.b.a=0))

theorem trace (h : d.Ready x) : Trace d x := by
  obtain ⟨v,_,u⟩ := Guarded.Ready.advance h d.ticks d.cells
  rw [d.action] at u
  change Guarded.Valid x (d.a.tile :: d.mid :: d.b.tile :: Guarded.delay d.pad) at v
  rw [Guarded.Valid,Guarded.Valid,Guarded.Valid] at v
  obtain ⟨l,a,_,g,b,_,r,c,_⟩ := v
  refine ⟨h.2,l,a,g,b,r,?_,u⟩
  rw [u]
  change _=d.b.tile.exit (d.mid.exit (d.a.tile.exit x)) 0
  rw [c,b,a]
  exact (d.action _).symm.trans (Guarded.delay.compute _ _)

theorem Trace.zero (h : Trace d x) : d.second x 0=d.mark x d.m 3 := by
  rw [h.second,(h.growth _ d.pos (Nat.le_refl _)).zero]
  have := d.pos
  cases d.first x 0 <;> simp [Velocity.magnitude,show d.m≠0 by omega]

theorem Trace.pulse (h : Trace d x) :
    d.second x 0=run x (d.a.ticks+78+820*d.m)
      ((d.a.ticks:Int)-d.a.cells-62-120*d.m) := by
  rw [h.zero,Loop.mark,checkpoint,Velocity.head,Loop.first,Guarded.Tile.exit,Guarded.after,
    Rotor.Front.move,←Ruler.add,Rotor.Front.move,←Ruler.add,shift,shift,shift,Ruler.frame]
  change run x (d.a.ticks+(78+820*d.m)) (_ + -(d.a.cells:Int)+↑(d.a.ticks+(78+820*d.m):Nat))=_
  congr 1 <;> omega

theorem Trace.decrement (h : Trace d x) :
    d.final x+(!x 0).toNat=d.initial+base d.a*base d.b*(run x d.period 0).toNat := by
  have a := write h.low
  have b := write h.high
  rw [h.second,Bool.not_not] at b
  change value d.a x+_=d.a.a+base d.a*(d.first x 0).toNat at a
  have c := congrArg (fun z => base d.a*z) b
  simp only [Nat.mul_add,←Nat.mul_assoc] at c
  rw [h.ret,Loop.final,Loop.initial]
  omega

end Rule30.Two.Feedback.Five.Stationary
