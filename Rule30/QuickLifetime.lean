import Rule30.QuickTwentyMemory

/-!
The temporal period is fifteen. A sixteen-bit set on the right
will support a stable two-phase memory under this boundary.
-/
namespace Rule30.Quick.Lifetime
open Decade (Rail Pair push pull pairs rewind Schedule)

def turn (w : Nat) := ((w >>> 1) &&& 16383) ||| ((w &&& 1) <<< 14)
def inverse (p : Nat × Nat) := (turn p.1 ^^^ (p.1 ||| p.2),p.1)
def column : Nat → Nat × Nat
  | 0 => (11775,4096)
  | i+1 => inverse (column i)
def field (t i : Nat) : Pair :=
  ((column i).1.testBit (t%15),(column i).2.testBit (t%15))
def ground (t : Nat) : Rail := fun i => (field t i).1
def cmd (t : Nat) := field t 0

theorem period (t : Nat) : ground (t+15)=ground t := by
  funext i
  rw [ground,ground,field,field,show (t+15)%15=t%15 by omega]

private theorem bit (w t : Nat) :
    (turn w).testBit (t%15)=w.testBit ((t+1)%15) := by
  rw [turn,Nat.testBit_or,Nat.testBit_and]
  rw [show 16383=2^14-1 by decide,Nat.testBit_two_pow_sub_one,
    Nat.testBit_shiftLeft,Nat.testBit_and]
  by_cases h : t%15<14
  · simp [h,show ¬14≤t%15 by omega,show 1+t%15=(t+1)%15 by omega]
  simp [show t%15=14 by omega,show (t+1)%15=0 by omega]

theorem backward (t i : Nat) :
    field t (i+1)=push (ground (t+1) i) (field t i) := by
  simp only [field,column,inverse,Nat.testBit_xor,Nat.testBit_or,bit,
    ground,push,localRule]

theorem restore (t : Nat) : pull (ground (t+1)) (cmd t)=ground t := by
  have m (i : Nat) : pairs (ground (t+1)) (cmd t) i=field t i := by
    induction i with
    | zero => rfl
    | succ i ih => rw [pairs,backward,ih]
  funext i
  exact congrArg Prod.fst (m i)

theorem step {x : Nat} (t : Nat) (m : Decade.Matches (cmd t) x) :
    Rule30.step (Decade.packed (ground t) x)=
      Decade.packed (ground (t+1)) (Watched.tick (cmd t).1 x) := by
  rw [←restore t]
  exact Decade.one _ _ _ m

end Rule30.Quick.Lifetime
