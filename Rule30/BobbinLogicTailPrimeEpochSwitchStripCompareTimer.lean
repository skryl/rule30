import Rule30.BobbinLogicTailPrimeEpochSwitchStripTrainRearm

/-! A short comparison with autonomous timer reload. The timer has
two settings, zero and one. Its zero flag, the comparison program,
the hold pin and an adjacent target are four independent cells. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Timer

structure State where
  program : Bool
  zero : Bool
  hold : Bool
  target : Bool
  deriving Repr, DecidableEq

namespace State

def word (u : State) : Word :=
  [u.target,u.program,true,u.zero,false,false,false,false,true,u.hold,false,
   false,true,true,true,true,false,false,false,false,true]

def test (u : State) := u.program ^^ u.zero

def flag (u : State) := !(u.zero ^^ u.hold)

def next (u : State) : State :=
  ⟨if u.hold then u.program else u.test,u.flag,u.hold,
    u.target ^^ (!u.hold && !u.test)⟩

def release (u : State) : Nat := if u.zero then 9 else 17

def gate (u : State) : Nat := if u.zero then 16 else 18

def series (u : State) : Nat → State
  | 0 => u
  | m+1 => (u.series m).next

theorem length (u : State) : u.word.length=21 := rfl

theorem frozen (u : State) (h : u.hold=true) : u.next=u := by
  obtain ⟨s,r,c,b⟩ := u
  cases c <;> cases r <;> cases b <;> simp_all [next,flag]

theorem running (u : State) (h : u.hold=false) :
    u.next.program=u.test ∧ u.next.zero=(!u.zero) ∧ u.next.hold=false ∧
      u.next.target=(u.target ^^ !u.test) := by
  simp [next,h,flag]

theorem holdPin (u : State) (m : Nat) : (u.series m).hold=u.hold := by
  induction m with
  | zero => rfl
  | succ m ih => exact ih

end State

def bits (u : State) (n : Nat) := Rearm.flight (Rearm.value u.word) n

def bit (u : State) (n j : Nat) := (bits u n).testBit j

def Exposes (u : State) :=
  (bit u 2 3,bit u 3 2,bit u 4 1)=(u.zero,false,u.test) ∧
  (u.zero=false → (bit u 10 3,bit u 11 2,bit u 12 1)=(true,false,!u.program)) ∧
  (bit u u.release 1,bit u u.release 2,bit u u.release 3)=
    (u.program ^^ !u.flag,u.flag,u.flag) ∧
  bit u 9 3=u.flag ∧ bit u 17 3=u.flag ∧ bit u 19 1=u.next.program

def Opens (u : State) :=
  (bit u u.gate 0,bit u u.gate 1,bit u u.gate 2,bit u u.gate 3)=
    (u.target,!u.test,false,true)

set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

private theorem finite : ∀s r c b : Bool,
    let u := State.mk s r c b
    bits u 256=Rearm.value u.next.word := by decide +kernel

private theorem localChecks : ∀s r c b : Bool,
    let u := State.mk s r c b
    Exposes u ∧ (c=false → Opens u) := by
  unfold Exposes Opens
  decide +kernel

theorem rewrites (u : State) : bits u 256=Rearm.value u.next.word := by
  cases u
  exact finite _ _ _ _

theorem reads (u : State) : Exposes u ∧ (u.hold=false → Opens u) := by
  cases u
  exact localChecks _ _ _ _

end Rule30.WriteChain.Strip.Head.Train.Compare.Timer
