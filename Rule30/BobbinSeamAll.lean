import Rule30.BobbinSeamPeriod

/-! A pulse is a property of a time interval alone. No source word or command is needed. -/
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


theorem originFrame : frame A u 0=(Hinge.rig A u).baseClock.row (age 0 (A.input u)) := by
  have a : Hinge.active A u 0 := fun i h => by omega
  apply onGrid
  rw [Nat.add_zero,atDate _ _ a]
  rfl

theorem rawCycle (t r : Nat) :
    Rightmost (frame A u (t+(Hinge.rig A u).rate*2^r)) (frame A u t)
      ((Hinge.rig A u).baseClock.tap r) := by
  let b := Hinge.rig A u
  have e := b.baseClock.front (age 0 (A.input u)) r
  rw [Queue.Fast.Clock.add,←originFrame] at e
  have h := Ruler.front e t
  rw [←moves,←moves,←moves,Nat.zero_add,Nat.zero_add,Nat.add_comm] at h
  exact h

theorem rawReturn (t d r : Nat) (h : 0<r) :
    (∀ z>(Hinge.rig A u).baseClock.tap r,frame A u (t+d) z=frame A u t z) ↔
      (Hinge.rig A u).rate*2^r∣d := by
  constructor
  · intro e
    let b := Hinge.rig A u
    have f : ∀ z≥b.baseClock.tap r+1,frame A u (t+d) z=frame A u t z :=
      fun _ l => e _ (by unfold b at *;omega)
    let m := b.rate*t-t
    have u' := Ruler.same f m
    have q : t+m=b.rate*t := Nat.add_sub_of_le (Nat.le_mul_of_pos_left _ b.speed)
    rw [←moves,←moves,show t+d+m=t+m+d by omega,q,moves A u (b.rate*t) d,
      show frame A u (b.rate*t)=b.baseClock.row (age 0 (A.input u)+t) by
        rw [←Nat.zero_add (b.rate*t),moves,originFrame,Queue.Fast.Clock.add];rfl] at u'
    exact (rawPeriod b.baseClock _ (show _=2^b.socket.power from rfl) _ _ h _).mp
      (fun _ l => u' _ (by unfold b at *;omega))
  rintro ⟨k,rfl⟩
  rw [Nat.mul_comm _ k,moves]
  have z := (rawCycle A u t r).2
  rw [moves] at z
  exact tailRepeats z k

theorem rawWidth (t s r : Nat) (h : 0<r) :
    (∃ z,t<z ∧ z<s ∧
      Rightmost (frame A u s) (frame A u z) ((Hinge.rig A u).baseClock.tap r)) ↔
        t+(Hinge.rig A u).rate*2^r<s := by
  constructor
  · rintro ⟨z,l,g,f⟩
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt g)
    have := Nat.le_of_dvd (show 0<d by omega) ((rawReturn A u z d r h).mp f.2)
    omega
  intro l
  have := Nat.mul_pos (Hinge.rig A u).speed (Nat.two_pow_pos r)
  let z := s-(Hinge.rig A u).rate*2^r
  have e : z+(Hinge.rig A u).rate*2^r=s := by unfold z;omega
  have f := rawCycle A u z r
  rw [e] at f
  exact ⟨z,by omega,by omega,f⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Seam
