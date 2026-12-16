import Rule30.CanalBallotTrainFacts

/-! Apertures for a reusable two-bit intervention. At each input the
unbounded eastern tail can vary freely. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ballot.Repair

def band (n z : Nat) : Stage := ⟨n-6,z%2^(n-6),[z>>>(n-6)]⟩

def feed : Nat := 0xde4d46832815b6b43a3761b3
def head : Nat := 0xc4e0996f6eb69fd4de719c
def second (u : Bool) : Nat :=
  if u then 0x2880ffdf9fec3491329c else 0x2880ffdfb8477435329c
def front (u : Bool) : Nat := if u then 0x576ee0aed40adb else 0x6f26a341940adb
def shifted (u : Bool) : Nat :=
  if u then 0x15dbb82bb502b6d68746ec367964b51329c else 0x1bc9a8d06502b6d68746ec367964b51329c
def change (z i : Nat) (u : Bool) := z ^^^ (u.toNat <<< i)
def wait (u : Bool) := if u then 176 else 163

set_option maxRecDepth 7600
set_option maxHeartbeats 14000000
set_option Elab.async false

theorem start : Screen.check 88 (· == head) 33 12 (band 96 feed)=true := by decide +kernel
theorem next (u : Bool) : Screen.check 79 (· == second u) 20 45
    (band 88 (change head 25 u))=true := by cases u <;> decide +kernel
theorem veto (u : Bool) : Screen.check 11 (· == 0x1a7) (wait u) 65
    (band 79 (change (second u) 18 (!u)))=true := by cases u <;> decide +kernel
theorem normal : Screen.check 56 (· == front false) 96 45 (band 88 head)=true := by
  decide +kernel
theorem rescue : Screen.check 56 (· == front true) 76 65
    (band 79 (change (second true) 18 true))=true := by decide +kernel
theorem renew (u : Bool) : Screen.check 88 (· == head) 162 13 (band 138 (shifted u))=true := by
  cases u <;> decide +kernel

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ballot.Repair
