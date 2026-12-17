import Rule30.BobbinSeamPulse

/-! Every candidate appendant tap has a pulse on the launch interval exactly in the high branch. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Seam
open Action (act below rep)
open Pops (steps)
set_option Elab.async false
set_option maxRecDepth 5500
set_option maxHeartbeats 950000

open HiddenTile.Ivy.Fifo (Word line)

variable {w w' : Word} {t : Nat} {x y z C : Tape} {p q : Digit} {j k m n : Nat}

open Rotor.Front.Pair.Compass
open Queue.Binary (age body)
open Copper.GuardDuet (Board)
open QueueVeto.Frontier.Trace (edit)

variable (A : Hinge.Test) (u : Word) {i : Nat}


theorem emission (i : Nat) (d : Bool) :
    Queue.Binary.emit source i d=if d then birth (phase i) else [] := by
  have e : Queue.phase source (3*i)=HiddenTile.Ivy.Fifo.cursor source i := by
    apply Fin.ext
    change (3*i)/3%_ = i%_
    rw [Nat.mul_div_cancel_left _ (by decide : 0<3)]
  rw [Queue.Binary.emit,Queue.production,e]
  cases d
  · rfl
  change HiddenTile.Ivy.Fifo.table source i=birth (phase i)
  rfl

theorem launchGap {d : Bool} (e : line source (A.input u) i=d::w) :
    Hinge.time A u (i+1)=Hinge.time A u i+
      (Hinge.rig A u).rate*Queue.Binary.cost source i d w := by
  have h := alive A u e
  have a : Hinge.active A u i := fun m l => h m (by omega)
  have b := atDate A u h
  rw [transition _ _ e,←emission,←(Queue.Binary.crossed source i d w).2,Nat.mul_add,
    ←e,←atDate _ _ a] at b
  have f := when A u a
  have g := when A u h
  omega

theorem writeCost (i : Nat) (d : Bool) (w : Word) (r : Nat)
    (l : r<(birth (phase i)).length) :
    2^(i+(d::w).length+r+1)<Queue.Binary.cost source i d w ↔ d=true := by
  rw [Queue.Binary.cost,Queue.Binary.pop,emission,List.length_cons,
    show i+(w.length+1)+r+1=i+1+w.length+1+r by omega,
    Nat.pow_add _ (i+1+w.length+1),Nat.pow_succ _ (i+1+w.length)]
  cases d
  · simp only [Bool.false_eq_true,if_false,body,Nat.mul_zero,Nat.add_zero,iff_false]
    have b := Nat.pow_le_pow_right (by decide : 0<2)
      (show i+2≤i+1+w.length+1+r by omega)
    rw [Nat.pow_add _ _ 2,Nat.pow_add _ (i+1+w.length+1),Nat.pow_succ _ (i+1+w.length)] at b
    change 2^i*4≤_ at b
    omega
  simp only [if_true,Nat.mul_one,iff_true]
  have b := Nat.pow_le_pow_right (by decide : 0<2) l
  rw [Nat.pow_succ] at b
  have f := (Queue.Binary.bounds (birth (phase i))).1
  have q := Nat.mul_le_mul_left (2^(i+1+w.length)*2)
    (show 2^r≤body (birth (phase i)) by have := Nat.two_pow_pos r;omega)
  have := Nat.two_pow_pos i
  omega

theorem writes {d : Bool} (e : line source (A.input u) i=d::w) (r : Nat)
    (l : r<(birth (phase i)).length) :
    Pulse A u i (i+(line source (A.input u) i).length+r+1) ↔ d=true := by
  rw [pulse _ _ (alive _ _ e) _ (by omega),launchGap _ _ e,e,
    Nat.add_lt_add_iff_left,Nat.mul_lt_mul_left (Hinge.rig A u).speed,writeCost _ _ _ _ l]

end Rule30.ForwardLoom.Bobbin.Fifo.Seam
