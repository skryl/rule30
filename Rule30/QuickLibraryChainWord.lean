import Rule30.QuickLibraryChainMemory

/-!
A whole-register transition. The first two old digits supply a
signed XOR. Every further output digit has an effective finite
formula. Given the consumed bit, the resulting word determines the
old one. The scan index is absent from both formulas.
-/
namespace Rule30.Quick.Seven.Library.Chain.Stage
open Braid

def correction (c : Stage) (x : Row) :=
  c.memory x 0 1 ^^ c.datum x 0

def send (c : Stage) (x : Row) (w : Nat → Bool) (i : Nat) :=
  let k := c.number x w (i+2)
  (c.child x (c.read x k)).memory x (k/2) i

def restore (c : Stage) (x : Row) (v : Bool) (w : Nat → Bool) (i : Nat) :=
  let k := (c.child x v).number x w (i+1)
  c.memory x (2*k+(c.phase x v).toNat) (i+1)

variable {x : Row} (c : Stage) (h : Levels x)

theorem first (m : Nat) : c.memory x m 0=c.read x m := rfl

theorem second (m : Nat) : c.memory x m 1=moving x (c.load m) (c.output x) := rfl

include h

private theorem shift (i : Nat) (le : i≤(c.rule x).delay) (m : Nat) :
    (c.memory x m 1 ^^ moving x (c.load m+i) (c.output x))=
      (c.memory x 0 1 ^^ moving x (c.load 0+i) (c.output x)) := by
  induction i with
  | zero =>
    rw [Nat.add_zero,Nat.add_zero,c.second,c.second,Bool.xor_self,Bool.xor_self]
  | succ i ih =>
    have u : mask x (c.output x) (c.load m+i)=mask x (c.output x) (c.load 0+i) := by
      clear ih
      induction m with
      | zero => rfl
      | succ m g => exact ((c.linked h).uniform _ le _).symm.trans g
    have tick (j : Nat) : moving x (j+1) (c.output x)=
        (moving x j (c.output x) ^^ mask x (c.output x) j) :=
      moving_step x j _
    rw [show c.load m+(i+1)=c.load m+i+1 by omega,
      show c.load 0+(i+1)=c.load 0+i+1 by omega,tick,tick,
      ←Bool.xor_assoc,←Bool.xor_assoc,u,ih (by omega)]

theorem operand (m : Nat) :
    c.datum x m=(c.memory x m 1 ^^ c.correction x) := by
  have a := c.shift h _ (Nat.le_refl _) m
  rw [←c.fires,←c.fires] at a
  rw [correction,datum,datum,←a]
  simp

theorem output_bit (m : Nat) :
    (c.child x (c.read x m)).memory x (m/2) 0=
      ((c.memory x m 1 ^^ c.correction x) ^^ (c.rule x).issue (c.memory x m 0)) := by
  rw [first,c.result h,c.operand h]
  rfl

theorem forward (m i : Nat) :
    c.send x (c.memory x m) i=(c.child x (c.read x m)).memory x (m/2) i := by
  let k := c.number x (c.memory x m) (i+2)
  have e : c.Same x k m (i+2) := by
    unfold k
    rw [c.decode h]
    exact c.residue h _ _
  obtain ⟨a,g⟩ := (c.consume h k m (i+1)).mp e
  change (c.child x (c.read x k)).memory x (k/2) i=_
  rw [←a]
  exact g _ (by omega)

theorem backward (m i : Nat) :
    c.restore x (c.read x m) (c.send x (c.memory x m)) i=c.memory x m (i+1) := by
  let a := c.read x m
  let z := c.child x a
  let k := z.number x (z.memory x (m/2)) (i+1)
  let j := 2*k+(c.phase x a).toNat
  have u : c.read x j=a := c.pair h k _
  have v : j/2=k := by unfold j;cases c.phase x a <;> simp <;> omega
  have same : c.Same x m j (i+2) := by
    apply (c.consume h m j (i+1)).mpr
    refine ⟨u.symm,?_⟩
    change z.Same x (m/2) (j/2) (i+1)
    rw [v]
    intro l hl
    exact ((z.realizes h (z.memory x (m/2)) (i+1)).2 l hl).symm
  rw [show c.send x (c.memory x m)=z.memory x (m/2) from funext (c.forward h m)]
  exact (same _ (by omega : i+1<i+2)).symm

end Rule30.Quick.Seven.Library.Chain.Stage
