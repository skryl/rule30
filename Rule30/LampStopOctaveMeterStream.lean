import Rule30.LampStopOctaveMeterGateRead

/-!
A stream contains ordinary signed jobs or comparisons. A comparison
retains the integer and returns the controller to one on ordinary
paths. Every comparison has its own station and the same capacity.
-/
namespace Rule30.LampStop.Octave.Meter.Stream
open HiddenFollow.Phase
open Wander (Cmd space time value)

inductive Event where
  | work (a : Job)
  | check

def Event.job : Event → Job
  | .work a => a
  | .check => ⟨.one,false⟩

def Event.cells (g : Nat) : Event → List Cmd
  | .work a => task a
  | .check => Gate.gate g

def Event.ticks (g : Nat) : Event → Nat
  | .work _ => 837142
  | .check => Gate.ticks g

def Event.width (g : Nat) : Event → Nat
  | .work _ => 1116843
  | .check => Gate.width g

def jobs (u : List Event) := u.map Event.job
def compile (g : Nat) (u : List Event) := u.flatMap (Event.cells g)
def span (g : Nat) (u : List Event) := (u.map (Event.width g)).sum
def budget (g : Nat) (u : List Event) := (u.map (Event.ticks g)).sum
def level (d : Bool) (X : Nat) (u : List Event) : Int := ↑X+change d (jobs u)
def size (B : Nat) (u : List Event) := B+u.length+1

theorem one (g : Nat) (e : Event) (d : Bool) :
    space (e.cells g)=e.width g ∧
    (↑(time d (e.cells g)):Int)+3060*e.job.effect d=↑(e.ticks g) ∧
    value d (e.cells g)=e.job.act.apply d := by
  cases e with
  | work a => exact unit a d
  | check =>
    obtain ⟨a,b,c⟩ := Gate.costs d g
    refine ⟨a,?_,c⟩
    rw [Event.cells,Event.ticks,b,show Event.check.job.effect d=0 by rfl]
    omega

theorem steps (g : Nat) (u : List Event) (d : Bool) :
    space (compile g u)=span g u ∧
    (↑(time d (compile g u)):Int)+3060*change d (jobs u)=↑(budget g u) ∧
    value d (compile g u)=state d (jobs u) := by
  induction u generalizing d with
  | nil => simp [compile,jobs,span,budget,space,time,value,state,change]
  | cons e u ih =>
    obtain ⟨a,_,b,t,_⟩ := Wander.algebra d (e.cells g) (compile g u)
    obtain ⟨p,q,y⟩ := one g e d
    obtain ⟨s,k,v⟩ := ih (e.job.act.apply d)
    rw [show compile g (e::u)=e.cells g++compile g u by rfl,
      show jobs (e::u)=e.job::jobs u by rfl,
      show span g (e::u)=e.width g+span g u by simp [span],
      show budget g (e::u)=e.ticks g+budget g u by simp [budget],a,b,t,p,y,s,v,state,change]
    exact ⟨rfl,by omega,rfl⟩

theorem length_jobs (u : List Event) : (jobs u).length=u.length := List.length_map _

theorem inside (g : Nat) (u : List Event) : budget g u+7429*u.length≤span g u := by
  induction u with
  | nil => simp [budget,span]
  | cons e u ih =>
    rw [show span g (e::u)=e.width g+span g u by simp [span],
      show budget g (e::u)=e.ticks g+budget g u by simp [budget],List.length_cons]
    cases e <;> simp only [Event.ticks,Event.width,Gate.width,Gate.ticks,Gate.length] <;>
      omega

theorem split (g : Nat) (u v : List Event) :
    compile g (u++v)=compile g u++compile g v ∧
    span g (u++v)=span g u+span g v ∧
    budget g (u++v)=budget g u+budget g v ∧ jobs (u++v)=jobs u++jobs v := by
  have s (a b : List Nat) : (a++b).sum=a.sum+b.sum := by
    induction a with
    | nil => simp
    | cons _ _ ih => simp [ih,Nat.add_assoc]
  simp [compile,span,budget,jobs,s]

theorem interval (d : Bool) (B X : Nat) (u : List Event) (h : X≤B) :
    - (↑u.length:Int)≤level d X u ∧ level d X u≤↑B+↑u.length := by
  have a := bound d (jobs u)
  rw [length_jobs] at a
  unfold level
  omega

theorem gate_split (g : Nat) (u v : List Event) :
    compile g (u++.check::v)=compile g u++(Gate.gate g++compile g v) ∧
    span g (u++.check::v)=span g u+(Gate.width g+span g v) ∧
    budget g (u++.check::v)=budget g u+(Gate.ticks g+budget g v) := by
  obtain ⟨p,q,r,_⟩ := split g u (.check::v)
  rw [p,q,r]
  simp [span,budget,compile,Event.cells,Event.ticks,Event.width]

end Rule30.LampStop.Octave.Meter.Stream
