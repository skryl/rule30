import Rule30.SuccinctTernaryMeterFlash

/-!
A binary repetition count loads an arbitrary physical balance. The
following independent triple can add another pulse. Every later cycle
retains the exact new amount in a readable pulse train. The selector
reads the old count before allowing the triple pulse.
-/
namespace Rule30.Succinct.Ternary.Meter.Cycle

set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 4500
attribute [local irreducible] Rule30.run

namespace Bank
def operand (n : Nat) (x : Bool) : Word := .join (.copies n (.lit [true])) (.lit [x])
def input (n : Nat) (x y z : Bool) := data (operand n x) (operand n y) (operand n z)
def seed (n : Nat) (x y z : Bool) := row (operand n x) (operand n y) (operand n z)
def amount (n : Nat) (x y z : Bool) := n+(x && y && z).toNat

variable (n : Nat) (x y z : Bool)

theorem firstBits (j : Nat) (h : j<n) : (operand n x).bit j=true := by
  simp [operand,Word.width,Word.bit,Word.lookup,h,show j%1=0 by omega]

theorem finalBit : (operand n x).bit n=x := by
  simp [operand,Word.width,Word.bit,Word.lookup]

theorem later (k : Nat) : (operand n x).bit (n+1+k)=false := by
  apply Word.outside
  simp [operand,Word.width]

theorem loaded (j : Nat) (h : j≤n) : score (operand n x) (operand n y) (operand n z) j=j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [score,ih (by omega),firstBits _ _ _ h,firstBits _ _ _ h,firstBits _ _ _ h]
    rfl

theorem written (k : Nat) :
    score (operand n x) (operand n y) (operand n z) (n+1+k)=amount n x y z := by
  induction k with
  | zero =>
    rw [Nat.add_zero,score,loaded _ _ _ _ _ (Nat.le_refl _),finalBit,finalBit,finalBit]
    rfl
  | succ k ih =>
    rw [←Nat.add_assoc,score,ih,later]
    rfl

theorem selector :
    let r := seed n x y z
    let j := 4*n+1
    (∀q<n,flash r j q=false) ∧ flash r j n=(x && y && z) := by
  obtain ⟨_,e,h,_⟩ := transfer (operand n x) (operand n y) (operand n z) n
  rw [loaded _ _ _ _ _ (Nat.le_refl _)] at h
  rw [finalBit,finalBit,finalBit] at e
  dsimp only [seed]
  rw [installed]
  constructor
  · intro q hq
    apply unlit
    rwa [h]
  apply Bool.eq_iff_iff.mpr
  rw [selected _ _ _ (by rw [h];exact Nat.le_refl _),h,e]
  simp

theorem retain (k : Nat) :
    let j := 4*(n+1+k)
    let m := amount n x y z
    let s := input n x y z
    (∀q<m,pulse s j q=true) ∧ pulse s j m=false ∧
    Rule30.run (seed n x y z) (202+137904*j) (-99-57230*↑j)=decide (0<m) := by
  have h := (entry (operand n x) (operand n y) (operand n z) (n+1+k)).2
  rw [written] at h
  have e := firstFailure (s:=input n x y z) (j:=4*(n+1+k))
  rw [input,h] at e
  refine ⟨e.1,e.2,?_⟩
  rw [seed,nonempty,written]

end Bank
end Rule30.Succinct.Ternary.Meter.Cycle
