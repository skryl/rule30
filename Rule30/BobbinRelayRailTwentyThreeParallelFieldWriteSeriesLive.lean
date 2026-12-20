import Rule30.BobbinRelayRailTwentyThreeParallelFieldWriteSeriesStore
import Rule30.BobbinRelayRailTwentyThreeParallelFieldWriteGateRelease

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
All instructions enabled, repeated forever. Earlier instructions
produce the carry received on the live contact. Every activation
can drive the whole subsequent series. Neither a deadline nor
the number of visits enters the initial row.
-/

namespace Field.Write.Series
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x y s : Tape} {n i j k : Nat} {b c d : Bool}

def ones : Bits := fun _ => true
def stock := rules ones 0
def tape (c : Bool) := board ones c
def amount (b : Bool) (j : Nat) := if b then 0 else j
def event (c : Bool) (j : Nat) := 96*j+12*amount c j+17
def ray (j : Nat) := port j+17

theorem common (j : Nat) : rules ones j=stock := rfl

theorem steady : Stable stock := stable _ _

theorem literalStock : stock=slot true stock := expose ones 0

theorem levels (c : Bool) (j : Nat) : count ones c j=amount c j := by
  induction j with
  | zero => cases c <;> rfl
  | succ j ih => rw [count,ih];cases c <;> rfl

theorem progressing (c : Bool) (j : Nat) :
    Running (steps (tape c) (96*j)) (port j) (amount c j) c ∧
    drop (steps (tape c) (96*j)) (port j)=slot true stock := by
  obtain ⟨h,a⟩ := flow ones c j
  rw [levels] at h
  exact ⟨h,a.trans literalStock⟩

theorem sample (c : Bool) (j r : Nat) (l : r≤amount c j) :
    let t := 96*j+12*r
    let n := ray j
    steps (tape c) (t+8) n=false ∧
    steps (tape c) (t+17) n=(c || !(amount c j==r)) ∧
    steps (tape c) (t+20) n=(amount c j==r) := by
  obtain ⟨h,a⟩ := progressing c j
  have g := Gate.tracePin (by unfold port;omega) h a l
  dsimp only
  simp only [Nat.add_assoc,steps_add (tape c) (96*j)]
  exact g

theorem positive (c : Bool) (j : Nat) :
    steps (tape c) (96*(j+1)+20) (ray (j+1))=c := by
  obtain ⟨h,a⟩ := progressing c (j+1)
  rw [steps_add,ray,Gate.release (by unfold port;omega) h a]
  cases c <;> simp [amount]

theorem pinAt (c : Bool) (j : Nat) : steps (tape c) (event c j) (ray j)=c := by
  have g := (sample c j (amount c j) (Nat.le_refl _)).2.1
  simpa [event] using g

def trial (c : Bool) (j : Nat) (b : Bool) :=
  RingScan.replace (steps (tape c) (event c j)) (ray j) b

theorem renewed (h : Running x (port j) i c) (p : drop x (port j)=slot true stock)
    (b : Bool) (k : Nat) :
    let z := RingScan.replace (steps x (12*i+17)) (ray j) b
    let y := steps z (79+96*k)
    Running y (port (j+1+k)) (amount b (k+1)) b ∧
    drop y (port (j+1+k))=slot true stock := by
  dsimp only
  induction k with
  | zero =>
    have t := Gate.terminal (by unfold port;omega) h p steady b
    dsimp only at t
    rw [show port j+152=port (j+1) by unfold port;omega,
      show (!b).toNat=amount b (0+1) by cases b <;> rfl] at t
    exact ⟨t.1,t.2.trans literalStock⟩
  | succ k ih =>
    obtain ⟨h,p⟩ := advance (by unfold port;omega) ih.1 ih.2
    have e : amount b (k+1)+(plus true b).toNat=amount b (k+1+1) := by
      cases b <;> rfl
    rw [e] at h
    rw [stack,cycle steady] at p
    rw [show port (j+1+(k+1))=port (j+1+k)+152 by unfold port;omega,Nat.mul_succ,
      ←Nat.add_assoc,steps_add _ (79+96*k)]
    exact ⟨h,p.trans literalStock⟩

theorem changed (c : Bool) (j : Nat) (b : Bool) (k : Nat) :
    let y := steps (trial c j b) (79+96*k)
    Running y (port (j+1+k)) (amount b (k+1)) b ∧
    drop y (port (j+1+k))=slot true stock := by
  obtain ⟨h,p⟩ := progressing c j
  have a := renewed h p b k
  rw [←steps_add,←Nat.add_assoc] at a
  exact a

end Field.Write.Series

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
