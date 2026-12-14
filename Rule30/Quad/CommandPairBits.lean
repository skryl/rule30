import Rule30.Quad.CommandPairProgram

/-!
A packed calculation of the actual data stream. Both the issued
and the stored pair can be selected independently of the fixed
initial input 11, in separate diagnostic runs.
-/
namespace Rule30.Quad.Command.Pair

def digits (a : Nat) : List Op → Nat
  | [] => 0
  | o::os => (a.testBit 6).toNat + 2*(match fast o a with
    | 0 => digits 0 os
    | k+1 => digits (k+1) os)

theorem digitStep (a : Nat) (o : Op) (os : List Op) :
    digits a (o::os)=(a.testBit 6).toNat+2*digits (fast o a) os := by
  rw [digits];cases fast o a <;> rfl

def nand (p q : Bool) := !(p && q)

def mask := 2^19-1+2^32+2^47+2^62+2^64
def sample (p q : Bool) :=
  2^18-1 + 2^18*(nand p q).toNat + 2^32*(!p).toNat + 2^47*q.toNat +
    2^62*p.toNat + 2^64*(!q).toNat

def Checked (m : Mode) (p q : Bool) :=
  (middleWord m p q).testBit 6=source m q ∧
  (loadedWord m p q).testBit 1080=write m p ∧
  (loadedWord m p q).testBit 536=write m q ∧
  digits (register m p q) ops &&& mask=sample p q

instance (m : Mode) (p q : Bool) : Decidable (Checked m p q) := by
  unfold Checked
  infer_instance

set_option maxRecDepth 60000
set_option maxHeartbeats 50000000
private theorem t0 : Checked .natural false false := by decide +kernel
private theorem t1 : Checked .natural false true := by decide +kernel
private theorem t2 : Checked .natural true false := by decide +kernel
private theorem t3 : Checked .natural true true := by decide +kernel
private theorem t4 : Checked .issue false false := by decide +kernel
private theorem t5 : Checked .issue false true := by decide +kernel
private theorem t6 : Checked .issue true false := by decide +kernel
private theorem t8 : Checked .storage false false := by decide +kernel
private theorem t9 : Checked .storage false true := by decide +kernel
private theorem t10 : Checked .storage true false := by decide +kernel

theorem checked (m : Mode) (p q : Bool) : Checked m p q := by
  cases m <;> cases p <;> cases q
  · exact t0
  · exact t1
  · exact t2
  · exact t3
  · exact t4
  · exact t5
  · exact t6
  · exact t3
  · exact t8
  · exact t9
  · exact t10
  · exact t3

end Rule30.Quad.Command.Pair
