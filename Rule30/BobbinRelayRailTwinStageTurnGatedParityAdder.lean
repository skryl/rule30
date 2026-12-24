import Rule30.BobbinRelayRailTwinStageTurnGatedParityCone

/-!
Rule 30 combines the count parity with the independent speed marker. The two copies of the sum and the carry feed the next NAND update.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

variable {x : Tape} {p b : Bool} {n : Nat}

def Inputs (x : Tape) (n : Nat) (p b : Bool) :=
  steps x 26 (n+29)=(b) ∧
  steps x 26 (n+30)=(b) ∧
  steps x 26 (n+31)=(!b) ∧
  steps x 26 (n+32)=(!b) ∧
  steps x 26 (n+33)=(p) ∧
  steps x 26 (n+34)=(false) ∧
  steps x 26 (n+35)=(false) ∧
  steps x 26 (n+36)=(!p)

def Middle (x : Tape) (n : Nat) (p b : Bool) :=
  steps x 27 (n+31)=(true) ∧
  steps x 27 (n+32)=(b) ∧
  steps x 27 (n+33)=(!(p ^^ b)) ∧
  steps x 27 (n+34)=(p || (!b)) ∧
  steps x 27 (n+35)=(p) ∧
  steps x 27 (n+36)=(!p)

def Adder (x : Tape) (n : Nat) (p b : Bool) :=
  steps x 28 (n+33)=(p ^^ b) ∧
  steps x 28 (n+34)=(p ^^ b) ∧
  steps x 28 (n+35)=(!(p || b)) ∧
  steps x 28 (n+36)=(p || b)

def Reuse (x : Tape) (n : Nat) (p b : Bool) :=
  steps x 29 (n+35)=(!(p && b)) ∧
  steps x 29 (n+36)=(!(p ^^ b))

theorem inputs (a : Ready x n p b) : Inputs x n p b := by
  unfold Inputs
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals apply read a (by decide) (by decide)
  all_goals cases p <;> cases b <;> decide +kernel

theorem hop (x : Tape) (n t q : Nat) :
    steps x (t+1) (n+(q+2))=
      (steps x t (n+(q+2)) ^^ (steps x t (n+(q+1)) || steps x t (n+q))) := by
  rw [steps,←Nat.add_assoc,←Nat.add_assoc,push]

theorem combine (a : Inputs x n p b) : Middle x n p b := by
  obtain ⟨w0,w1,w2,w3,w4,w5,w6,w7⟩ := a
  unfold Middle
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [hop x n 26 29,w2,w1,w0] <;> cases p <;> cases b <;> rfl
  · rw [hop x n 26 30,w3,w2,w1] <;> cases p <;> cases b <;> rfl
  · rw [hop x n 26 31,w4,w3,w2] <;> cases p <;> cases b <;> rfl
  · rw [hop x n 26 32,w5,w4,w3] <;> cases p <;> cases b <;> rfl
  · rw [hop x n 26 33,w6,w5,w4] <;> cases p <;> cases b <;> rfl
  rw [hop x n 26 34,w7,w6,w5] <;> cases p <;> cases b <;> rfl

theorem add (a : Middle x n p b) : Adder x n p b := by
  obtain ⟨w0,w1,w2,w3,w4,w5⟩ := a
  unfold Adder
  refine ⟨?_,?_,?_,?_⟩
  · rw [hop x n 27 31,w2,w1,w0] <;> cases p <;> cases b <;> rfl
  · rw [hop x n 27 32,w3,w2,w1] <;> cases p <;> cases b <;> rfl
  · rw [hop x n 27 33,w4,w3,w2] <;> cases p <;> cases b <;> rfl
  rw [hop x n 27 34,w5,w4,w3] <;> cases p <;> cases b <;> rfl

theorem reuse (a : Adder x n p b) : Reuse x n p b := by
  obtain ⟨w0,w1,w2,w3⟩ := a
  unfold Reuse
  refine ⟨?_,?_⟩
  · rw [hop x n 28 33,w2,w1,w0] <;> cases p <;> cases b <;> rfl
  rw [hop x n 28 34,w3,w2,w1] <;> cases p <;> cases b <;> rfl

theorem gates (a : Ready x n p b) :
    Inputs x n p b ∧ Middle x n p b ∧ Adder x n p b ∧ Reuse x n p b := by
  have i := inputs a
  have y := combine i
  have e := add y
  exact ⟨i,y,e,reuse e⟩

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity
