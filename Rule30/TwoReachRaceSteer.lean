import Rule30.TwoReachRaceLive

/-!
At the physical packet read, optionally toggle just its output bit.
The very same remaining tape performs subtraction, generates the
chosen duration, and combines elapsed time with a fresh increment.
-/
namespace Rule30.Two.Reach.Race.Timed
open Feedback.Five
open Routing.Op (LeftEq)
open Arrival (choose)
open Motion (program charge)

def send (r : Router) (a : Rearm.Command) (x : Row) (e : Bool) := a.tile.exit (r.exit x e)

def Setup.route (b : Setup) (n : Nat) (r : Router) (a : Rearm.Command) (x : Row) (e : Bool) :=
  b.land n (send r a x e)

structure Linked (b : Setup) (r : Router) (a : Rearm.Command) (x : Row)
    (n k z : Nat) (q e : Bool) : Prop where
  input : x 0=q
  seen : r.Seen x
  select : r.exit x e 0=(!(r.issue q ^^ e))
  subtract : Rearm.Step (Rearm.align (r.exit x e) a) a
  borrow : send r a x e 0=charge r a q e
  cycle : ∀ m, m≤choose (charge r a q e) n →
    Cycle b (b.route n r a x e) k z (choose (charge r a q e) n) m

variable (b : Setup) (r : Router) (a : Rearm.Command) (n k z : Nat) (q e : Bool)

theorem Setup.steer (h : 0<n) : Linked b r a (b.tape (program r a) n k z q) n k z q e := by
  let x := b.tape (program r a) n k z q
  let y := b.full (program r a) n z q
  let t := Velocity.feed (b.slots n) (b.target z)
  have high : Track x y (r.cells+(a.cells+b.window n k)) := by
    rw [show r.cells+(a.cells+b.window n k)=b.span (program r a) n k by
      unfold Setup.span Setup.window Velocity.width
      rw [show Guarded.cells (program r a)=r.cells+(a.cells+0) by rfl]
      omega]
    exact b.same _ _ _ _ _
  have p := Velocity.wire.ready (Guarded.compile (program r a) t) q
  have l : LeftEq y (r.tape (Rearm.tile a t)) := p.1
  have input : y 0=q := p.2.1
  obtain ⟨seen,u,v,g⟩ := Router.send l e
  have f := high.router e
  rw [input] at v
  have w : Track (send r a x e) (send r a y e) (b.window n k) := f.after
  obtain ⟨_,d,c,z'⟩ := a.tile.send u g
  have out : send r a x e 0=charge r a q e := by
    change send r a y e 0=a.apply (r.exit y e 0) at c
    rw [w 0 (by omega),c,v,Rearm.Command.apply,Bool.not_not]
    rfl
  obtain ⟨tape,mark⟩ := Setup.receive (z:=z) h w d z'
  rw [out] at mark
  exact ⟨b.input _ _ _ _ _,high.seen seen,(f 0 (by omega)).trans v,f.step u g,out,
    fun m le => tape.cycle mark le⟩

theorem natural (x : Row) : b.route n r a x false=b.outlet (program r a) n x := by
  rw [Setup.route,send,Router.aligned,Guarded.Tile.exit,Guarded.after_after,Setup.land]
  change Rotor.Front.Pair.Compass.checkpoint
    (Velocity.head (Velocity.out x (program r a))) (b.slots n)=_
  exact Velocity.align ..

def delta (b : Setup) (n : Nat) (a : Rearm.Command) (t : Nat) :=
  3+a.ticks+78+820*b.slots n+680+t

def place (b : Setup) (n : Nat) (r : Router) (a : Rearm.Command) (t : Nat) (i : Int) :=
  i+(delta b n a t:Int)-6*r.turns-2-a.cells-143-940*b.slots n-7751

theorem actual (x : Row) (t : Nat) (i : Int) :
    Ruler.frame (Arrival.inlet (b.route n r a x e)) t i=
      run (Motion.test r x e) (delta b n a t) (place b n r a t i) := by
  have h : Port.probe (r.gate x) e=(fun j => Motion.test r x e (j-6*(r.turns:Int))) := by
    funext j
    cases e <;> simp [Port.probe,Router.gate,Recurrent.frame,Motion.test,Motion.date,
      Motion.site,Recurrent.toggle,show j-6*(r.turns:Int)=2-6*(r.turns:Int) ↔ j=2 by omega]
  let y := Port.probe (r.gate x) e
  have eq : b.route n r a x e=Guarded.after y (3+a.ticks+78+820*b.slots n)
      (2+a.cells+143+940*b.slots n) := by
    rw [←Guarded.after_after y (3+a.ticks+78) (2+a.cells+143),
      ←Guarded.after_after y (3+a.ticks) (2+a.cells),
      ←Guarded.after_after y 3 2]
    unfold Setup.route Setup.land Rotor.Front.Pair.Compass.checkpoint Velocity.head Guarded.after
    simp only [Int.natCast_mul,Int.neg_mul]
    rfl
  rw [eq,Arrival.inlet,←Ruler.add,Rotor.Front.move,Guarded.after,Rotor.Front.move,←Ruler.add,
    Rotor.Front.shift,Rotor.Front.shift,Ruler.frame]
  unfold y
  rw [h,Recurrent.translate,delta,place,delta,Nat.add_assoc _ 680]
  congr 1 <;> omega

end Rule30.Two.Reach.Race.Timed
