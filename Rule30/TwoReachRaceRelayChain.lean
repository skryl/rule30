import Rule30.TwoReachRaceRelayTrace

/-!
A decision, subtraction, physical growth, conditionally enabled
increment, then another subtraction on a single tape. The final
borrow and lower continuation are ready for any subsequent tile.
-/
namespace Rule30.Two.Reach.Race.Timed.Relay
open Feedback.Five
open Routing.Op (LeftEq Pins)

structure Chain where
  r : Router
  a : Rearm.Command
  b : Setup
  n : Nat
  c : Rearm.Command

namespace Chain

def span (d : Chain) (w : Nat) :=
  d.r.cells+(d.a.cells+(Relay.cells d.b d.n+(d.c.cells+w)))
def time (d : Chain) :=
  d.r.ticks+(d.a.ticks+(Relay.ticks d.b d.n+d.c.ticks))
def target (d : Chain) (z : Row) :=
  d.r.tape (Rearm.tile d.a (make d.b d.n (Rearm.tile d.c z)))
def row (d : Chain) (z : Row) (w : Nat) (q : Bool) : Row := fun i =>
  if i< -(d.span w:Int) then false else Velocity.wire (d.target z) q i

def first (d : Chain) (x : Row) (e : Bool) := d.r.exit x e
def middle (d : Chain) (x : Row) (e : Bool) := d.a.tile.exit (d.first x e)
def last (d : Chain) (x : Row) (e : Bool) := (tile d.b d.n).exit (d.middle x e)
def out (d : Chain) (x : Row) (e : Bool) := d.c.tile.exit (d.last x e)
def request (d : Chain) (x : Row) (e : Bool) := Port.probe (d.r.gate x) e 2

structure Trace (d : Chain) (x : Row) (e : Bool) : Prop where
  seen : d.r.Seen x
  read : d.request x e=(d.r.issue (x 0) ^^ e)
  gate : d.first x e 0=(!d.request x e)
  low : Rearm.Step (Rearm.align (d.first x e) d.a) d.a
  borrow : d.middle x e 0=(d.request x e && decide (d.a.a=0))
  meter : Event d.b d.n (d.middle x e)
  carry : d.last x e 0=(!(d.middle x e 0) && wrap d.b)
  high : Rearm.Step (Rearm.align (d.last x e) d.c) d.c
  result : d.out x e 0=(!(d.last x e 0) && decide (d.c.a=0))
  guard : d.out x e 1=true

variable {d : Chain} {x y z : Row} {w : Nat}

theorem execute (s : Track x y (d.span w)) (l : LeftEq y (d.target z)) (e : Bool) :
    d.Trace x e ∧ Pins (d.out x e) w z := by
  have a : LeftEq y (d.r.tape (Rearm.tile d.a (make d.b d.n (Rearm.tile d.c z)))) := l
  obtain ⟨h,u,v,g⟩ := Router.send a e
  have first : Track (d.first x e) (d.first y e)
      (d.a.cells+(Relay.cells d.b d.n+(d.c.cells+w))) := s.router e
  have mid : Track (d.middle x e) (d.middle y e)
      (Relay.cells d.b d.n+(d.c.cells+w)) := first.after
  have last : Track (d.last x e) (d.last y e) (d.c.cells+w) := mid.after
  have term : Track (d.out x e) (d.out y e) w := last.after
  have seen := s.seen h
  have read : d.request x e=(d.r.issue (x 0) ^^ e) := by
    cases e <;> simp [request,Port.probe,Recurrent.toggle,seen.wire]
  have gate : d.first x e 0=(!d.request x e) := by
    rw [first 0 (by omega),read,s 0 (by omega)]
    exact v
  obtain ⟨_,p,j,t⟩ := d.a.tile.send u g
  obtain ⟨_,m,k,r⟩ := (tile d.b d.n).send p t
  obtain ⟨_,f,o,b⟩ := d.c.tile.send m r
  change d.middle y e 0=d.a.apply (d.first y e 0) at j
  change d.last y e 0=act d.b (d.middle y e 0) at k
  change d.out y e 0=d.c.apply (d.last y e 0) at o
  refine ⟨⟨seen,read,gate,first.step u g,?_,trace mid p t,?_,last.step m r,?_,
    (term 1 (by omega)).trans b⟩,fun i lo hi => (term i lo).trans (f i hi)⟩
  · rw [mid 0 (by omega),j,←first 0 (by omega),gate,Rearm.Command.apply,Bool.not_not]
  · rw [last 0 (by omega),k,mid 0 (by omega)];rfl
  rw [term 0 (by omega),o,last 0 (by omega)];rfl

theorem finite (d : Chain) (z : Row) (w : Nat) (q e : Bool) :
    let x := d.row z w q
    x 0=q ∧ d.Trace x e ∧ Pins (d.out x e) w z := by
  have s : Track (d.row z w q) (Velocity.wire (d.target z) q) (d.span w) :=
    fun _ h => if_neg (by omega)
  have u := Velocity.wire.ready (d.target z) q
  exact ⟨(s 0 (by omega)).trans u.2.1,execute s u.1 e⟩

theorem one (d : Chain) (z : Row) (w : Nat) (i : Int) :
    d.row z w false i≠d.row z w true i ↔ i=0 := by
  by_cases h : i=0
  · rw [h,(d.finite z w false false).1,(d.finite z w true false).1];simp
  simp [row,Velocity.wire,h]

theorem exterior (d : Chain) (z : Row) (w : Nat) (q : Bool) (i : Int)
    (hi : i< -(d.span w:Int) ∨ 1<i) : d.row z w q i=false := by
  rw [row]
  split
  · rfl
  rw [Velocity.wire,if_neg (by omega),if_neg (by omega),decide_eq_false (by omega)]

end Chain
end Rule30.Two.Reach.Race.Timed.Relay
