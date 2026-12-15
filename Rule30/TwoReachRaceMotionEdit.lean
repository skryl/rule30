import Rule30.TwoReachRaceMotion

/-!
The entire unbounded motion depends on one raw decision. A single
counterfactual inversion at that tick reverses every future growth
observation if and only if the independent low operand is zero.
-/
namespace Rule30.Two.Reach.Race.Motion
open Feedback.Five
open Rotor.Front.Pair.Compass (Record)
open Routing.Op (LeftEq)
open Recurrent (toggle translate)

def date (r : Router) := 13*r.turns
def site (r : Router) : Int := 2-6*(r.turns:Int)
def row (r : Router) (a : Rearm.Command) (q : Bool) := (patch (program r a) q).row []
def test (r : Router) (x : Row) (e : Bool) :=
  if e then toggle (run x (date r)) (site r) else run x (date r)
def atGate (r : Router) (a : Rearm.Command) (q e : Bool) := test r (row r a q) e
def source (r : Router) (a : Rearm.Command) (q e : Bool) :=
  a.tile.exit (r.exit (row r a q) e)
def charge (r : Router) (a : Rearm.Command) (q e : Bool) :=
  (r.issue q ^^ e) && decide (a.a=0)

variable (r : Router) (a : Rearm.Command) (q e : Bool)

theorem one (j : Int) : atGate r a q true j≠atGate r a q false j ↔ j=site r :=
  Recurrent.toggle_one _ _ _

theorem send :
    let x := row r a q
    let v := r.exit x e
    r.Seen x ∧ Rearm.Step (Rearm.align v a) a ∧
    LeftEq (source r a q e) Velocity.arm ∧
    source r a q e 0=charge r a q e ∧ source r a q e 1=true := by
  have h := Velocity.wire.ready (Guarded.compile (program r a) Velocity.arm) q
  have l : LeftEq (row r a q) (r.tape (a.tile.make Velocity.arm)) := by
    rw [row,built];exact h.1
  have p : row r a q 0=q := by rw [row,built];exact h.2.1
  obtain ⟨seen,t,v,u⟩ := Router.send l e
  obtain ⟨s,c,d,g⟩ := a.tile.send t u
  refine ⟨seen,s,c,?_,g⟩
  change source r a q e 0=a.apply (r.exit (row r a q) e 0) at d
  rw [d,v,p,Rearm.Command.apply,Bool.not_not]
  rfl

theorem grow (m : Nat) (l : 0<m) :
    Record (Velocity.magnitude (charge r a q e) m)
      (Rotor.Front.Pair.Compass.checkpoint (Velocity.head (source r a q e)) m) := by
  obtain ⟨_,_,t,b,g⟩ := send r a q e
  rw [← b]
  exact (Velocity.meter t g l).1

def observe (r : Router) (a : Rearm.Command) (q e : Bool) (m : Nat) :=
  run (atGate r a q e) (3+a.ticks+78+820*m)
    (site r-1+a.ticks-a.cells-62-120*m)

theorem read (m : Nat) (l : 0<m) : observe r a q e m=(!charge r a q e) := by
  obtain ⟨_,_,t,b,g⟩ := send r a q e
  have h := (Velocity.meter t g l).2
  rw [b] at h
  have z : Port.probe (r.gate (row r a q)) e=(fun i => atGate r a q e (i-6*(r.turns:Int))) := by
    funext i
    cases e <;> simp [Port.probe,Router.gate,Recurrent.frame,atGate,test,date,site,toggle,
      show i-6*(r.turns:Int)=2-6*(r.turns:Int) ↔ i=2 by omega]
  have s : source r a q e=(fun i => run (atGate r a q e) (3+a.ticks)
      (i-(6*(r.turns:Int)-1-a.ticks+a.cells))) := by
    funext i
    change Guarded.after (Port.exit (r.gate (row r a q)) e) a.ticks a.cells i=_
    rw [Port.exit,Guarded.after_after,z,Guarded.after,Rotor.Front.shift,Ruler.frame,translate]
    congr 1
    omega
  rw [s,translate,← run_add] at h
  rw [observe,← h,site]
  congr 1 <;> omega

theorem switch (m : Nat) (l : 0<m) :
    observe r a q true m≠observe r a q false m ↔ a.a=0 := by
  rw [read _ _ _ _ _ l,read _ _ _ _ _ l]
  unfold charge
  cases r.issue q <;> simp

end Rule30.Two.Reach.Race.Motion
