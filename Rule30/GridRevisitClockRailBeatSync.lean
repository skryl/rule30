import Rule30.GridRevisitClockRailBeatExtend

/-!
Reading the history of the countdown before its launch. Only three
phases are needed when the coordinate shifts four rays per inverse
step. Every possible carry is synchronized after those four rays.
-/
namespace Rule30.Grid.Revisit.ClockRail.Beat
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Race Growth
open Shadow.Control
open Counter (Window)
open LampStop.Quint
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8200

variable {x : Tape} {n i k t : Nat} {r : Digit.D} {b : Bool}

def phaseBits (i : Nat) : Nat :=
  match i%3 with
  | 0 => 0xc3bf8545c7830a4
  | 1 => 0xc3e527abb3c80f5
  | _ => 0xc409ada588d37f4

def bar (i : Nat) := Stage.periodic 60 (phaseBits i).testBit

theorem firstBar : drop stock 15=bar 0 := by
  have p : ∀j : Fin 60,bits.testBit ((15+j.val)%60)=(phaseBits 0).testBit j.val := by
    decide +kernel
  funext j
  rw [drop,stock,bar,Stage.periodic,Stage.periodic,
    show (15+j)%60=(15+j%60)%60 by omega]
  exact p ⟨j%60,by omega⟩

theorem rotate (i : Nat) : bar (i%3)=bar i := by simp [bar,phaseBits]

theorem joinFour (i : Nat) (q : Carry) : carry q (bar i) 4=hot := by
  rw [←rotate i]
  have z : ∀r : Fin 3,carry q (bar r.val) 4=hot := by cases q <;> decide +kernel
  exact z ⟨i%3,by omega⟩

theorem checkBar (i : Nat) :
    carry hot (drop (bar i) 4) 60=hot ∧
      ∀j : Fin 60, Shadow.Control.send hot (drop (bar i) 4) j.val=bar (i+1) j.val := by
  have z : ∀r : Fin 3, carry hot (drop (bar r.val) 4) 60=hot ∧
      ∀j : Fin 60, Shadow.Control.send hot (drop (bar r.val) 4) j.val=bar (r.val+1) j.val := by
    decide +kernel
  have e := z ⟨i%3,by omega⟩
  dsimp only at e
  rw [rotate i,←rotate (i%3+1),show (i%3+1)%3=(i+1)%3 by omega,rotate] at e
  exact e

theorem skip (h : drop x n=bar i) (k : Nat) : drop x (n+4+60*k)=drop (bar i) 4 := by
  funext j
  rw [Nat.add_assoc,Rec.split,h,drop,drop,bar,Stage.periodic,Stage.periodic,
    show (4+60*k+j)%60=(4+j)%60 by omega]

theorem sync (h : drop x n=bar i) (k : Nat) : state x (n+4+60*k)=hot := by
  induction k with
  | zero => rw [Nat.mul_zero,Nat.add_zero,along,h,joinFour]
  | succ k ih => rw [Nat.mul_succ,←Nat.add_assoc,along,ih,skip h,(checkBar _).1]

theorem retreat (h : drop x n=bar i) : drop (scan x) (n+4)=bar (i+1) := by
  funext j
  have g := (checkBar i).2 ⟨j%60,by omega⟩
  have u := handover x (n+4+60*(j/60))
  rw [sync h,skip h] at u
  have z := congrFun u (j%60)
  rw [drop,Nat.add_assoc,show 60*(j/60)+j%60=j by omega] at z
  have e : bar (i+1) (j%60)=bar (i+1) j := by simp [bar,Stage.periodic]
  exact z.trans (g.trans e)

theorem recover (h : drop (steps x t) n=stock) :
    drop x (n+15+4*t)=bar t := by
  have z (k : Nat) : drop (passes (steps x t) k) (n+15+4*k)=bar k := by
    induction k with
    | zero => rw [passes,Nat.mul_zero,Nat.add_zero,Rec.split,h,firstBar]
    | succ k ih => rw [passes,Nat.mul_succ,←Nat.add_assoc];exact retreat ih
  have q := z t
  rw [reverse_cancel] at q;exact q

end Rule30.Grid.Revisit.ClockRail.Beat
