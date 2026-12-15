import Rule30.MotorEchoClock

/-! Pull the common left preparation back through the counter ticks.
It only needs the reference run from starting count zero. The actual
count occupies the independent right part of the launch. -/
namespace Rule30.Quick.Seven.Library.Steer.Motor.Landing.Counter
open Ruler (frame add same)
open Rotor.Front (shift)
open Rotor.Front.Pair

def goal (p : Program) (n d t : Nat) : Row := fun i =>
  if i≤port n t then prelude (clock n d t) (port n t) t i
  else run (above p n d t 0) (820*n) i

def block (p : Program) (n d t : Nat) :=
  Back.repair (above p n d t 0) (820*n) (port n t) (goal p n d t)

def seed (p : Program) (n d t c : Nat) : Row := fun i =>
  if i≤ray n t then block p n d t i else above p n d t c i

def lastRow (p : Program) (n d t c : Nat) := run (seed p n d t c) (820*n)

variable (p : Program) (n d t c : Nat)

theorem behind :
    ∀ i>port n t, goal p n d t i=run (above p n d t 0) (820*n) i :=
  fun _ hi => if_neg (by omega)

theorem common_launch (a b : Nat) (i : Int) (lo : i<start n d t) :
    seed p n d t a i=seed p n d t b i := by
  unfold seed
  split
  · rfl
  exact source.left p a b _ (by omega)

theorem preserved (u : Nat) (i : Int) (hi : ray n t<i) :
    frame (seed p n d t c) u i=frame (source p c) u (i-start n d t) := by
  have h : frame (seed p n d t c) u i=frame (above p n d t c) u i :=
    same (a:=ray n t+1) (fun _ hj => if_neg (by omega)) u i (by omega)
  rwa [above,Rotor.Front.move,shift,Int.add_neg_eq_sub] at h

private theorem same_edge (hd : 1≤d) (u : Nat) (lt : u<820*n) (i : Int)
    (lo : ray n t<i) (hi : i≤ray n t+2) :
    frame (seed p n d t c) u i=frame (block p n d t) u i := by
  have base : ∀ j≥ray n t+1, block p n d t j=above p n d t 0 j :=
    fun j hj => (Back.restore (behind p n d t)).2 0 (by omega) j (by unfold port;omega)
  rw [same base u _ (by omega),←edge p n d t c hd lt hi]
  exact same (a:=ray n t+1) (fun _ hj => if_neg (by omega)) u i (by omega)

theorem lower_common (hd : 1≤d) (u : Nat) (le : u≤820*n) :
    ∀ i≤ray n t, frame (seed p n d t c) u i=frame (block p n d t) u i := by
  induction u with
  | zero =>
    rw [Ruler.origin,Ruler.origin]
    exact fun _ hi => if_pos hi
  | succ u ih =>
    have eq (i : Int) (hi : i≤ray n t+2) :
        frame (seed p n d t c) u i=frame (block p n d t) u i := by
      by_cases lo : i≤ray n t
      · exact ih (by omega) _ lo
      exact same_edge p n d t c hd u (by omega) i (by omega) hi
    intro i hi
    rw [add,add,Rotor.tick,Rotor.tick,eq i (by omega),eq (i+1) (by omega),eq (i+2) (by omega)]

theorem restored (hd : 1≤d) :
    Low (lastRow p n d t c) (clock n d t) (port n t) t := by
  intro i hi
  have e := lower_common p n d t c hd _ (Nat.le_refl _) (i-↑(820*n:Nat)) (by unfold port at hi;omega)
  rw [frame,frame,Int.sub_add_cancel,block,(Back.restore (behind p n d t)).1,
    goal,if_pos hi] at e
  exact e

theorem record (j : Int) (lo : -(d:Int)<j) :
    lastRow p n d t c (port n t+↑d+j)=Compass.checkpoint (source p c) n j := by
  have a := preserved p n d t c (820*n) (ray n t+↑d+j) (by omega)
  rw [frame,show ray n t+↑d+j+↑(820*n:Nat)=port n t+↑d+j by unfold port;omega,
    show ray n t+↑d+j-start n d t=j+ -940*↑n by unfold start;omega] at a
  exact a

end Rule30.Quick.Seven.Library.Steer.Motor.Landing.Counter
