import Rule30.BobbinCrossingSimulation

/-! The same three adjacent raw cells carry OR, NOR, AND and NAND on recurring visits. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Crossing
open HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Queue.Binary (age body)
open Queue.Tower.Sentry.Canal hiding First first
open Watched.Control.Motion.Vault.Ray (walk)
open Ruler (frame)
open Pin (rate top pattern header input live elapsed time returnDate)
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1300000

variable {x y : Row} {w : Word} {a b : Bool} {i j k m n p r s t : Nat}

def contact (n : Nat) (a b : Bool) (t : Nat) (u v w z : Bool) :=
  let x := real n a b t
  let j := site n t
  x j=u ∧ x (j+1)=v ∧ x (j+2)=w ∧ real n a b (t+1) (site n (t+1))=z

theorem contactRule (n : Nat) (a b : Bool) (t : Nat) :
    let x := real n a b t
    let j := site n t
    real n a b (t+1) (site n (t+1))=(x j ^^ (x (j+1) || x (j+2))) := by
  dsimp only [real]
  rw [run,step,show site n (t+1)=site n t+1 by rw [location,location];omega,
    Int.add_sub_cancel,show site n t+1+1=site n t+2 by omega]
  rfl

theorem gates (n : Nat) (a b : Bool) (m : Nat) (d : Nat)
    (u v w : Bool) (f : (walk (bits a b) d).testBit 0=u ∧
      (walk (bits a b) d).testBit 1=v ∧ (walk (bits a b) d).testBit 2=w) :
    contact n a b (early m+d) u v w (u ^^ (v || w)) ∧
    contact n a b (early m+d+4096) (!u) v w ((!u) ^^ (v || w)) := by
  have h : Top (frame (load n a b) (early m+d)) pin (walk (bits a b) d) := by
    rw [Ruler.add];exact (before _ _ _ _).run _
  have g := half n a b (early m+d)
  rw [←physical] at h
  rw [←physical,←physical] at g
  have c (t : Nat) (x y z : Bool)
      (p : view n (real n a b t) t pin=x) (q : view n (real n a b t) t (pin+1)=y)
      (r : view n (real n a b t) t (pin+2)=z) :
      contact n a b t x y z (x ^^ (y || z)) := by
    have j : real n a b t (site n t+1)=y := by
      rw [show site n t+1=point n t (pin+1) by unfold site point;omega];exact q
    have k : real n a b t (site n t+2)=z := by
      rw [show site n t+2=point n t (pin+2) by unfold site point;omega];exact r
    refine ⟨p,j,k,?_⟩
    rw [contactRule,j,k,show real n a b t (site n t)=x from p]
  have r := (h 0).trans f.1
  have s := (h 1).trans f.2.1
  have z := (h 2).trans f.2.2
  exact ⟨c _ _ _ _ r s z,c _ _ _ _
    ((Bool.eq_not_of_ne g.1).trans (congrArg Bool.not r))
    ((g.2 _ (by omega)).trans s) ((g.2 _ (by omega)).trans z)⟩

theorem logic (n : Nat) (a b : Bool) (m : Nat) :
    contact n a b (early m+39) true a b (!(a || b)) ∧
    contact n a b (early m+39+4096) false a b (a || b) ∧
    contact n a b (early m+153) a (a && !b) false (a && b) ∧
    contact n a b (early m+153+4096) (!a) (a && !b) false (!(a && b)) := by
  have u := gates n a b m 39 true a b (by cases a <;> cases b <;> decide +kernel)
  have v := gates n a b m 153 a (a && !b) false (by cases a <;> cases b <;> decide +kernel)
  rw [show (true ^^ (a || b))=(!(a || b)) by cases a <;> cases b <;> rfl,
    show ((!true) ^^ (a || b))=(a || b) by cases a <;> cases b <;> rfl] at u
  rw [show (a ^^ ((a && !b) || false))=(a && b) by cases a <;> cases b <;> rfl,
    show ((!a) ^^ ((a && !b) || false))=(!(a && b)) by cases a <;> cases b <;> rfl] at v
  exact ⟨u.1,u.2,v⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Crossing
