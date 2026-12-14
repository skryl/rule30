import Rule30.Quad.Suffix
import Rule30.CheckedStrip

/-!
One 512-tick forward step on two pairs of independent physical
registers and two lower bits. A first selector complements Y or Z.
The other bit controls whether to complement U or V. Since the
selector alternates, this other bit is the last written value.

The finite check packs all 128 inputs into lanes, with a kernel
proof that each lane follows ordinary Rule 30.
-/
namespace Rule30.HeadPipe
open Plan.Packed (bit update update_bit)
open Packet (evolve)

structure State where
  a : Bool
  y : Bool
  z : Bool
  u : Bool
  v : Bool
  r : Bool
  t : Bool
  deriving DecidableEq

def State.upper (s : State) :=
  16*s.a.toNat + 8*s.y.toNat + 4*s.z.toNat + 2*s.u.toNat + s.v.toNat

def State.rank (s : State) := 4*s.upper + 2*s.r.toNat + s.t.toNat

def flags (j : Nat) : State :=
  ⟨j.testBit 6,j.testBit 5,j.testBit 4,j.testBit 3,j.testBit 2,j.testBit 1,j.testBit 0⟩

def key := 0x785ffbe7da20

/-- Low bit first, beginning at ray −2. -/
def packed (s : State) := 64*key+s.rank

def advance (s : State) : State :=
  let b := if s.a then s.y else s.z
  let c := (0xfa50cc00 : Nat).testBit s.upper
  let d := (0xf9c9aff60939c69c : Nat).testBit (2*s.upper+s.r.toNat)
  ⟨!s.a,s.y ^^ !s.a,s.z ^^ s.a,s.u ^^ b,s.v ^^ !b,s.r ^^ c,s.t ^^ d⟩

def turn (s : State) : Nat → State
  | 0 => s
  | n+1 => advance (turn s n)

private theorem decode (s : State) : s.rank<128 ∧ flags s.rank=s := by
  obtain ⟨a,y,z,u,v,r,t⟩ := s
  decide +revert +kernel

theorem size (s : State) : packed s<2^53 := by
  have k : 64*key+128≤2^53 := by decide
  unfold packed
  have := (decode s).1
  omega

private def sample (f : State → State) :=
  CheckedStrip.snapshot 128 (fun j k => (packed (f (flags j))).testBit k) 53

private theorem source (f : State → State) (s : State) (i : Nat) :
    bit 128 (sample f) i s.rank=(packed (f s)).testBit i := by
  rw [sample,CheckedStrip.get (decode s).1,(decode s).2]
  by_cases a : i<53
  · simp [a]
  have k := Nat.lt_of_lt_of_le (size (f s))
    (Nat.pow_le_pow_right (by decide) (show 53≤i by omega))
  simp [a,Nat.testBit_lt_two_pow k]

private theorem lane {j y z : Nat} (p : ∀ i, bit 128 y i j=z.testBit i) (n k : Nat) :
    bit 128 (CheckedStrip.evolve 128 y n) k j=(evolve z n).testBit k := by
  induction n generalizing y z with
  | zero => exact p k
  | succ n ih =>
    rw [CheckedStrip.evolve,evolve]
    apply ih
    intro i
    rw [update_bit,p,p,p]
    simp only [update,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_shiftRight,localRule]
    rw [Nat.add_comm 1,Nat.add_comm (2*1)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem table :
    CheckedStrip.evolve 128 (sample id) 512=sample advance := by
  decide +kernel

theorem transition (s : State) : evolve (packed s) 512=packed (advance s) := by
  apply Nat.eq_of_testBit_eq
  intro k
  change (evolve (packed (id s)) 512).testBit k=_
  rw [←lane (source id s) 512 k,table,source advance]

/-- This identity is independent of both Z and V and of the
arbitrary data below R. -/
theorem third (s : State) (p : s.a=true) :
    (turn s 3).r=(s.r ^^ ((!s.y) || s.u)) := by
  obtain ⟨a,y,z,u,v,r,t⟩ := s
  decide +revert +kernel

theorem fourth (s : State) :
    let w := turn s 4
    w.a=s.a ∧ w.y=s.y ∧ w.z=s.z ∧ w.u=s.u ∧ w.v=s.v ∧
    w.r=(s.r ^^ (s.a ^^ s.u ^^ (s.y || s.z))) := by
  obtain ⟨a,y,z,u,v,r,t⟩ := s
  decide +revert +kernel

def start (y z r t : Bool) : State := ⟨false,y,z,false,true,r,t⟩

theorem first (y z r t : Bool) :
    let w := advance (start y z r t)
    w.y=(!y) ∧ w.z=z ∧ w.u=z ∧ w.v=z ∧ w.r=r := by
  decide +revert +kernel

theorem clock (y z r t : Bool) :
    let q := r ^^ (y || z)
    turn (start y z r t) 4=start y z q (t ^^ !q) := by
  decide +revert +kernel

end Rule30.HeadPipe
