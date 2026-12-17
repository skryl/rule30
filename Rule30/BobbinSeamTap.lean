import Rule30.BobbinSeamCommands

/-! A physical clock tap for any specified symbol, conditional on the decoded prefix. -/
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


theorem difference (i : Nat) (w : Word) (d : Bool) (v : Word) :
    age i (w++d::v)=age i (w++[false])+2^(i+1+w.length)*(d.toNat+2*body v) := by
  simp only [age,Queue.Binary.appended,body,Bool.toNat_false,Nat.mul_zero,Nat.add_zero,
    Nat.mul_one,Nat.pow_add,Nat.pow_one,Nat.mul_add,←Nat.mul_assoc]
  omega

def tap (i k : Nat) := (Hinge.rig A u).baseClock.tap (i+1+k)
def site (i k : Nat) := (Hinge.rig A u).point (Hinge.date A u i) (tap A u i k)

def mask (i : Nat) (w : Word) := (Hinge.rig A u).baseClock.row
    (age i (w++[false])) (tap A u i w.length)

theorem raw (a : Hinge.active A u i) {d : Bool}
    (e : line source (A.input u) i=w++d::w') :
    Hinge.now A u i (site A u i w.length)=(mask A u i w ^^ d) := by
  change Hinge.view A u i (tap A u i w.length)=_
  rw [Hinge.canonical _ _ a,e,difference,tap,Queue.Fast.Clock.stride]
  have eq : decide ((d.toNat+2*body w')%2=1)=d := by
    cases d <;> simp [Bool.toNat] <;> omega
  rw [eq]
  rfl

theorem rank (i k : Nat) : tap A u i k=tap A u (i+k) 0 := by
  unfold tap
  rw [show i+1+k=i+k+1+0 by omega]

theorem when (a : Hinge.active A u i) :
    Hinge.date A u i=Hinge.date A u 0+Hinge.time A u i := by
  cases i with
  | zero => rw [Hinge.time,Nat.sub_self,Nat.add_zero]
  | succ i =>
    have h : Hinge.date A u 0<Hinge.date A u (i+1) :=
      (Hinge.rig A u).orderedAt a (by omega)
    unfold Hinge.time
    omega

theorem travels (a : Hinge.active A u (i+k)) :
    site A u i k+↑(Hinge.time A u (i+k)-Hinge.time A u i)=site A u (i+k) 0 := by
  have b : Hinge.active A u i := fun j h => a j (by omega)
  have c : Hinge.time A u i≤Hinge.time A u (i+k) := by
    cases k with
    | zero => exact Nat.le_refl _
    | succ k => exact Nat.le_of_lt (Hinge.earlier _ _ a (by omega))
  unfold site Board.point
  rw [rank]
  have f := when A u b
  have g := when A u a
  omega

end Rule30.ForwardLoom.Bobbin.Fifo.Seam
