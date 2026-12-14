import Rule30.TransitSweepPick

/-!
After choosing the phase, the control and operand cycle through all
four combinations. A table with odd weight has one exceptional pair.
This gives a signed AND-controlled toggle, with a fixed truth table
independent of the sampled program and of all higher data.
-/
namespace Rule30.Transit.Sweep
open Ruler.Tapped.Flow (Bits Digital)

structure Gate where
  z : Bool
  left : Bool
  right : Bool

def Gate.pulse (g : Gate) (d b : Bool) :=
  g.z ^^ ((d ^^ g.left) && (b ^^ g.right))

def Gate.apply (g : Gate) (d b c : Bool) := c ^^ g.pulse d b

def signs (a b c u v w : Bool) : Gate :=
  if u=v then (if u=w then ⟨u,a,c⟩ else ⟨u,!a,b⟩)
  else if u=w then ⟨u,a,!c⟩ else ⟨v,!a,!b⟩

private theorem table : ∀ a b c u v w x : Bool,
    (u ^^ v ^^ w ^^ x)=true →
    let g := signs a b c u v w
    u=g.pulse a b ∧ v=g.pulse (!a) c ∧
      w=g.pulse a (!b) ∧ x=g.pulse (!a) (!c) := by decide

def calibrate (d : Device) (n b : Nat) :=
  signs (line d n b 0 0) (line d n b 0 1) (line d n b 1 1)
    (change d n b 0) (change d n b 1) (change d n b 2)

theorem calibrated {d : Device} {n b : Nat} (odd : good d n b=true) (q : Nat) :
    change d n b q=(calibrate d n b).pulse (line d n b q 0) (line d n b q 1) := by
  rw [good.odd] at odd
  let f := line d n b
  have u := table (f 0 0) (f 0 1) (f 1 1) _ _ _ _ odd
  have a := line.digital d n b
  have a1 : f 1 0= !f 0 0 := a 0 0
  have a2 : f 2 0=f 0 0 := by
    have g : f 2 0= !f 1 0 := a 0 1
    rw [g,a1,Bool.not_not]
  have a3 : f 3 0= !f 0 0 := (show f 3 0= !f 2 0 from a 0 2).trans (by rw [a2])
  have b2 : f 2 1= !f 0 1 := a 1 0
  have b3 : f 3 1= !f 1 1 := a 1 1
  induction q using Nat.strongRecOn with
  | ind q ih =>
    by_cases low : q<4
    · change change d n b q=(calibrate d n b).pulse (f q 0) (f q 1)
      rcases show q=0 ∨ q=1 ∨ q=2 ∨ q=3 by omega with rfl|rfl|rfl|rfl
      · exact u.1
      · rw [a1];exact u.2.1
      · rw [a2,b2];exact u.2.2.1
      rw [a3,b3];exact u.2.2.2
    have e := ih (q-4) (by omega)
    rw [show q=q-4+4 by omega,change.stable,line.stable _ _ _ _ _ (by decide),
      line.stable _ _ _ _ _ (by decide)]
    exact e

def start (d : Device) : Nat → Nat
  | 0 => pick d 0 (d.settle (level 1))
  | n+1 => pick d (n+1) (max (d.settle (level (n+2)))
      (start d n+period (n+1)+flight d n+1))

def bank (d : Device) (n : Nat) := line d n (start d n)
def gate (d : Device) (n : Nat) := calibrate d n (start d n)
def output (d : Device) (n q : Nat) := hit d n (start d n) q

variable (d : Device) (n q : Nat)

theorem start.ready : Ready d n (start d n) := by
  unfold Ready
  cases n with
  | zero => exact (pick.bounds ..).1
  | succ n =>
    rw [start]
    exact Nat.le_trans (Nat.le_max_left ..) (pick.bounds ..).1

theorem start.later : start d n+period (n+1)+flight d n+1≤start d (n+1) := by
  rw [start]
  exact Nat.le_trans (Nat.le_max_right ..) (pick.bounds ..).1

theorem start.good : Sweep.good d n (start d n)=true := by
  cases n <;> rw [start] <;> exact pick.chosen ..

theorem bank.digital : Digital (bank d n) := line.digital d n _

theorem physical_gate :
    change d n (start d n) q=(gate d n).pulse (bank d n q 0) (bank d n q 1) :=
  calibrated (start.good d n) q

theorem toffoli :
    output d n q=(gate d n).apply (bank d n q 0) (bank d n q 1) (bank d n q 2) := by
  rw [Gate.apply,← physical_gate,change,bank,output]
  simp [← Bool.xor_assoc]

end Rule30.Transit.Sweep
