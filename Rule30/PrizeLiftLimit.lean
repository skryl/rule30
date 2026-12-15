import Rule30.Basic

/-!
A limit on lifting spatial periods. This row has period 96 and loses
a factor of two in its first tick and another in its fifth. Thus a
uniform five-tick analogue of `LiftFour.global_four` is false, already
at p = 24. The example is spatially periodic on the whole line.
-/

namespace Rule30.Center.LiftFour

def exampleRow (i : Int) : Bool :=
  (0xe094ccf9f100172222040a7f : Nat).testBit (i%96).toNat

private theorem equal_mod (t : Nat) (i j : Int) (eq : i%96 = j%96) :
    run exampleRow t i = run exampleRow t j := by
  induction t generalizing i j with
  | zero => simp [run,exampleRow,eq]
  | succ t ih =>
    rw [run,step,step,ih (i-1) (j-1) (by omega),ih i j eq,ih (i+1) (j+1) (by omega)]

set_option maxHeartbeats 2000000 in
private theorem block : ∀ k : Fin 96,
    run exampleRow 5 k.val = run exampleRow 5 (↑k.val+24) := by decide +kernel

theorem five_limit :
    (∀ i : Int, run exampleRow 5 i = run exampleRow 5 (i+24)) ∧
    exampleRow 0 ≠ exampleRow 48 := by
  refine ⟨?_,by decide +kernel⟩
  intro i
  let k : Fin 96 := ⟨(i%96).toNat,by omega⟩
  have eq : i%96 = (↑k.val:Int) := by simp [k]; omega
  exact (equal_mod 5 i k.val (by omega)).trans
    ((block k).trans (equal_mod 5 (↑k.val+24) (i+24) (by omega)))

end Rule30.Center.LiftFour
