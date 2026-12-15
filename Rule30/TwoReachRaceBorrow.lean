import Rule30.TwoReachRaceLoop

/-!
The query at the physical packet port is the amount subtracted.
Its conditional borrow sets a growing Compass interval whose actual
zero flag supplies the high subtraction. The final borrow is the
input of the next packet computation.
-/
namespace Rule30.Two.Reach.Race.Machine
open Feedback.Five
open Feedback.Five.Stationary (base write)
open Rotor.Front.Pair.Compass (Record)

def request (w : Machine) (x : Row) (e : Bool) := Port.probe (w.r.gate x) e 2
def borrow (w : Machine) (x : Row) (e : Bool) := w.d.first (w.stage x e) 0

structure Round (w : Machine) (x : Row) (e : Bool) : Prop where
  seen : w.r.Seen x
  select : w.request x e=(w.r.issue (x 0) ^^ e)
  launch : w.stage x e 0=(!w.request x e)
  low : Rearm.Step (Rearm.align (w.stage x e) w.d.a) w.d.a
  choice : w.borrow x e=(w.request x e && decide (w.d.a.a=0))
  growth : ∀ i, 0<i → i≤w.d.m →
    Record (Velocity.magnitude (w.borrow x e) i) (w.d.mark (w.stage x e) i)
  second : w.d.second (w.stage x e) 0=(!w.borrow x e)
  high : Rearm.Step (Rearm.align (w.d.second (w.stage x e)) w.d.b) w.d.b
  ret : w.finish x e 0=w.d.b.tile.exit (w.d.second (w.stage x e)) 0
  result : w.finish x e 0=(w.borrow x e && decide (w.d.b.a=0))
  next : w.Ready (w.finish x e)

variable {w : Machine} {x : Row} {e : Bool}

theorem round (h : w.Ready x) (e : Bool) : w.Round x e := by
  obtain ⟨s,u,v,j,p⟩ := run_body h e
  have q : w.request x e=(w.r.issue (x 0) ^^ e) := by
    cases e <;> simp [request,Port.probe,Recurrent.toggle,s.wire]
  rw [← q] at u
  rw [body,Guarded.Valid,Guarded.Valid,Guarded.Valid] at v
  obtain ⟨l,a,_,g,b,_,r,c,_⟩ := v
  have choice : w.borrow x e=(w.request x e && decide (w.d.a.a=0)) := by
    change w.borrow x e=w.d.a.apply (w.stage x e 0) at a
    rw [a,u,Rearm.Command.apply,Bool.not_not]
  have k : w.finish x e 0=(w.borrow x e && decide (w.d.b.a=0)) := by
    rw [p,act,u,Bool.not_not,choice]
  refine ⟨s,q,u,l,choice,g,b,r,?_,k,j⟩
  change _=w.d.b.tile.exit (w.d.mid.exit (w.d.a.tile.exit (w.stage x e))) 0
  rw [c,b,k]
  change _=w.d.b.apply (!w.borrow x e)
  rw [Rearm.Command.apply,Bool.not_not]

theorem Round.zero (g : w.Round x e) :
    w.d.second (w.stage x e) 0=w.d.mark (w.stage x e) w.d.m 3 := by
  rw [g.second,(g.growth _ w.d.pos (Nat.le_refl _)).zero]
  have := w.d.pos
  cases w.borrow x e <;> simp [Velocity.magnitude,show w.d.m≠0 by omega]

theorem Round.pulse (g : w.Round x e) :
    w.d.second (w.stage x e) 0=run (w.stage x e) (w.d.a.ticks+78+820*w.d.m)
      ((w.d.a.ticks:Int)-w.d.a.cells-62-120*w.d.m) := by
  rw [g.zero,Stationary.Loop.mark,Velocity.physical,Stationary.Loop.first,Guarded.Tile.exit,
    Guarded.after]
  change run (fun i => run (w.stage x e) w.d.a.ticks (i+ -↑w.d.a.cells+↑w.d.a.ticks))
    (78+820*w.d.m) _=_
  rw [show (fun i : Int => run (w.stage x e) w.d.a.ticks (i+ -↑w.d.a.cells+↑w.d.a.ticks))=
       (fun i => run (w.stage x e) w.d.a.ticks (i-(↑w.d.a.cells-↑w.d.a.ticks))) by
         funext i;congr 1;omega,
    Recurrent.translate,← run_add]
  congr 1 <;> omega

theorem Round.decrement (g : w.Round x e) :
    w.d.final (w.stage x e)+(w.request x e).toNat=
      w.d.initial+base w.d.a*base w.d.b*(w.finish x e 0).toNat := by
  have a := write g.low
  have b := write g.high
  rw [g.launch,Bool.not_not] at a
  rw [g.second,Bool.not_not] at b
  change Stationary.value w.d.a (w.stage x e)+_=w.d.a.a+base w.d.a*(w.borrow x e).toNat at a
  have c := congrArg (fun z => base w.d.a*z) b
  simp only [Nat.mul_add,←Nat.mul_assoc] at c
  rw [g.ret,Stationary.Loop.final,Stationary.Loop.initial]
  omega

theorem Round.next_bit (g : w.Round x e) :
    w.finish x e 0=((w.r.issue (x 0) ^^ e) && decide (w.d.a.a=0) && decide (w.d.b.a=0)) := by
  rw [g.result,g.choice,g.select]

theorem forever (w : Machine) (q : Bool) (i : Nat) :
    let v := run (w.input q) (w.period*i)
    w.Round v false ∧ w.finish v false=run (w.input q) (w.period*(i+1)) := by
  exact ⟨round (w.ready q i) false,by rw [regular,Nat.mul_succ,run_add]⟩

end Rule30.Two.Reach.Race.Machine
