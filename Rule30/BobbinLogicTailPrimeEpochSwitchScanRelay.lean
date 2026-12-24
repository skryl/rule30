import Rule30.BobbinLogicTailPrimeEpochSwitchScanPeriod

/-! Two consecutive sweeps of the same word. The first computes and
stores a guarded toggle. The second reads the altered pair and sends
the result through arbitrarily many independent data cells. The initial
word has no argument for the live input bit. -/

namespace Rule30.WriteChain.Scan.Relay

set_option maxHeartbeats 5000000

def program (x y : Bool) (q : Nat → Bool) : Word
  | 0 => (false,true)
  | 1 => (x,y)
  | 2 => (y || !x,q 0)
  | i+3 => (q i,q (i+1))

def first (c x y : Bool) (q : Nat → Bool) := sweep (c,false) (program x y q)

def carry (c x y : Bool) (q : Nat → Bool) : Nat → Bool
  | 0 => y ^^ (c || x)
  | i+1 => q i ^^ carry c x y q i

theorem decision (c x y : Bool) (q : Nat → Bool) :
    flow (c,false) (program x y q) 1 = (!c,c) ∧
    first c x y q 1 = (!x, y ^^ (c && !x)) ∧
    (flow (c,false) (first c x y q) 1).1=true ∧
    (flow (c,false) (first c x y q) 2).1=carry c x y q 0 := by
  cases c <;> cases x <;> cases y <;> exact ⟨rfl,rfl,rfl,rfl⟩

private theorem available (c x y b : Bool) :
    send (send (!c,c) (x,y)) (y || !x,b)=(b,false) := by
  cases c <;> cases x <;> cases y <;> cases b <;> rfl

private theorem onward (a b : Bool) : send (a,false) (a,b)=(b,false) := by
  cases a <;> cases b <;> rfl

/-- The original data are literal in separate physical cells. A zero
selector reaches every one of these cells on the following sweep. -/
theorem waiting (c x y : Bool) (q : Nat → Bool) (i : Nat) :
    flow (c,false) (program x y q) (i+3)=(q i,false) := by
  induction i with
  | zero =>
    rw [show 0+3=2+1 by rfl,flow,flow,(decision c x y q).1]
    exact available _ _ _ _
  | succ i ih =>
    rw [show i+1+3=(i+3)+1 by omega,flow,ih]
    exact onward _ _

theorem ready (c x y : Bool) (q : Nat → Bool) (i : Nat) :
    first c x y q (i+2)=(false,q i) := by
  have h := handoff (c,false) (program x y q) (i+2)
  rw [show i+2+1=i+3 by omega,waiting] at h
  have z := congrArg store h
  rw [stored] at z
  rw [first,z,store]
  simp

/-- Every outgoing bit is used as the incoming control of the
next write. No running XOR is present in the program definition. -/
theorem propagate (c x y : Bool) (q : Nat → Bool) (i : Nat) :
    (flow (c,false) (first c x y q) (i+2)).1=carry c x y q i := by
  induction i with
  | zero => exact (decision c x y q).2.2.2
  | succ i ih =>
    rw [show i+1+2=(i+2)+1 by omega,flow,ready,send,carry]
    simp only [Marker.gate,Bool.not_false,Bool.and_true,ih]

end Rule30.WriteChain.Scan.Relay
