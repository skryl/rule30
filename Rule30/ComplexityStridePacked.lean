import Rule30.ComplexityStrideCheck

/-!
The two-tick transition has a simple five-site expression. This permits
a packed checker for long registers on the same four-site supply.
-/
namespace Rule30.Complexity.Stride
set_option Elab.async false

theorem formula (a b c d e : Bool) :
    next a b c d e = (e ^^ ((b || a) && (c == d))) := by
  decide +revert +kernel

theorem openEnd (v : Frame) :
    guarded v=(v 0 || (v 1 ^^ v 2)) := by
  exact (by decide : ∀a b c : Bool,
    (a || (c ^^ (b || a)))=(a || (b ^^ c))) _ _ _

namespace Packed

def input (x w : Nat) := (x % (2^w)) ||| (4 <<< w)

def update (x : Nat) :=
  let z := x ||| (x <<< 1)
  (x >>> 3) ^^^ (z ^^^ (z &&& ((x >>> 1) ^^^ (x >>> 2))))

def check (x y w : Nat) :=
  guarded (extend w x.testBit) &&
    (update (input x w) % (2^w) == y)

variable {i w x y : Nat}

theorem raw (x : Nat) (l : i<w+3) :
    (input x w).testBit i=extend w x.testBit i := by
  rw [input,Nat.testBit_or,Nat.testBit_mod_two_pow,Nat.testBit_shiftLeft,extend]
  by_cases z : i<w
  · simp [z,show ¬ i≥w by omega]
  have f : i≥w := by omega
  rw [if_neg z,decide_eq_false z,decide_eq_true f,Bool.false_and,Bool.true_and,Bool.false_or]
  rcases (by omega : i-w=0 ∨ i-w=1 ∨ i-w=2) with e|e|e <;> rw [e] <;> rfl

theorem left (x i : Nat) :
    (x ||| (x <<< 1)).testBit i=(x.testBit i || x.testBit (i-1)) := by
  rw [Nat.testBit_or,Nat.testBit_shiftLeft]
  cases i with
  | zero => simp
  | succ i => simp

theorem bits (x i : Nat) : (update x).testBit i=advance x.testBit i := by
  simp only [update,Nat.testBit_xor,Nat.testBit_and,left,Nat.testBit_shiftRight,
    advance,formula]
  rw [Nat.add_comm 3 i,Nat.add_comm 1 i,Nat.add_comm 2 i]
  exact (by decide : ∀z u c d : Bool, (z ^^ (u ^^ (u && (c ^^ d))))=
    (z ^^ (u && (c == d)))) _ _ _ _

theorem correct (g : check x y w=true) : Turn w x.testBit y.testBit := by
  rw [check,Bool.and_eq_true,beq_iff_eq] at g
  refine ⟨g.1,?_⟩
  intro i l
  have a := congrArg (fun z : Nat => z.testBit i) g.2
  dsimp only at a
  rw [Nat.testBit_mod_two_pow,decide_eq_true l,Bool.true_and,bits,advance,
      raw _ (by omega),raw _ (by omega),raw _ (by omega),raw _ (by omega),
      raw _ (by omega)] at a
  exact a

end Packed

namespace Bank

def PackedCycle (b : Bank) : Prop :=
  ∀i : Fin b.period, Packed.check (b.word i.val) (b.word (i.val+1)) b.width=true

theorem sequence {b : Bank} (h : b.PackedCycle) (p : 0<b.period) (j : Nat) :
    Turn b.width (b.bits j) (b.bits (j+1)) := by
  have v : b.bits (j%b.period+1)=b.bits (j+1) := by
    unfold bits word
    rw [Nat.mod_add_mod]
  rw [←v,←phase b j]
  exact Packed.correct (h ⟨j%b.period,Nat.mod_lt _ p⟩)

theorem runPacked {b : Bank} (h : b.PackedCycle) (p : 0<b.period)
    {x : Row} {u : Int} {j : Nat} (a : loaded x u b.width (b.bits j)) (t : Nat) :
    loaded (run x (2*t)) (u-t) b.width (b.bits (j+t)) :=
  program (z:=fun i => b.bits (j+i)) (fun i => sequence h p (j+i)) a t

end Bank
end Rule30.Complexity.Stride
