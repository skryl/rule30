import Rule30.CompassRaceNext

/-!
At confirmation, the chosen ray retains the scale of the surviving
queue. Its width is measured against the current left edge. The
return station can be referred to the old origin with no older row.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Race
open Pulse (Word)
open CTS (Program)
open Ring (row scale)
open Queue (install)
open Center (Edge)

def ringStamp (x : Row) (u : Nat) := (chooseRing x u).map (u*·)

def queueStamp (x : Row) (r : Int) (u : Nat) :=
  (chooseQueue x r u).map fun b => if b then u else 3*u

theorem ringOrigin (j : Nat) (b : Bool) (w : Word) :
    ringStamp (row j (b::w)) (32*scale j)=some (32*Ring.skip j b w) := by
  rw [ringStamp,chooseR,Ring.skip,←Nat.mul_assoc]
  rfl

theorem queueOrigin (p : Program) (j : Nat) (b : Bool) (w : Word) :
    queueStamp (install p j (b::w)) (Queue.stop p) (unit (Queue.panel p) j)=
      some ((Queue.panel p).P*Queue.skip j b) := by
  rw [queueStamp,chooseQ,List.head?_cons]
  cases b with
  | true => rfl
  | false =>
    change some (3*unit (Queue.panel p) j)=_
    rw [Queue.skip,if_neg (by decide),Nat.pow_succ,unit,Nat.mul_add,←Nat.mul_assoc _ _ 2]
    congr 1;omega

theorem keptRing (j : Nat) (b : Bool) (w : Word) (t a : Nat)
    (g : ringStamp (row j (b::w)) (32*scale j)=some a) :
    let y := run (row j (b::w)) t
    ∃ l r, Edge y l ∧ Beam.Front y r ∧ readOrigin (ray a t) r 6=↑a ∧
      readWidth (ray a t) l=64*Ring.launch (j+1) w := by
  rw [ringOrigin,Option.some.injEq] at g
  subst a
  obtain ⟨l,r,p,h,v,u⟩ := ringWidth (Ring.launch j (b::w)) (32*Ring.skip j b w) t
  exact ⟨l,r,p,h,u,by rw [v,←(Ring.skipped j b w).2.2];omega⟩

theorem keptQueue (p : Program) (j : Nat) (b : Bool) (w : Word) (t a : Nat)
    (g : queueStamp (install p j (b::w)) (Queue.stop p) (unit (Queue.panel p) j)=some a) :
    let y := run (install p j (b::w)) t
    ∃ l r, Edge y l ∧ y r=true ∧ (∀ k>r,y k=false) ∧
      readOrigin (ray a t) r (Queue.stop p)=↑a ∧
      readWidth (ray a t) l=2*((Queue.panel p).P*Queue.launch (j+3) w) := by
  rw [queueOrigin,Option.some.injEq] at g
  subst a
  obtain ⟨l,r,h,v,z,i,u⟩ := queueWidth p j (b::w) ((Queue.panel p).P*Queue.skip j b) t
  exact ⟨l,r,h,v,z,u,by rw [i,←Queue.pop j b w,Nat.mul_add];omega⟩

theorem multiplyR (j : Nat) : 32*scale (j+1)=16*(32*scale j) := by
  rw [Ring.stepScale];omega

theorem multiplyQ (p : Program) (j : Nat) :
    unit (Queue.panel p) (j+3)=8*unit (Queue.panel p) j := by
  rw [unit,unit,Nat.pow_add,←Nat.mul_assoc];omega

end Rule30.Rotor.Front.Pair.Compass.Race
