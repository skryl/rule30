import Rule30.LampEchoAdderData

/-!
The comparator is evaluated for either setting v of the first
physical register copy. Other than that single test, all listed
rounds are samples of the original unedited processor.
-/
namespace Rule30.Quick.LampEcho.Adder

set_option Elab.async false
set_option maxHeartbeats 4500000
set_option maxRecDepth 16000

def probe (x : Nat) (v : Bool) := changeBit (word x 8) 0 v
def out (x : Nat) (v : Bool) := phase 0 (probe x v) 16

abbrev Verified (x : Nat) (a b v : Bool) :=
  let s := a || b
  let c := a && b
  let z := a ^^ b
  Five (word x 7) true true false s true ∧
  Five (word x 8) s s false s false ∧
  Clean 0 (probe x v) 16 ∧
  Five (out x v) true true (!v) false (!(v && c)) ∧
  Five (word x 11) (!z) (!z) false z true ∧
  Five (word x 20) s s false z (!z)

private theorem table : ∀ a b v : Bool, Verified (head a b) a b v := by decide +kernel

private theorem same {x y : Nat} {a b c d e : Bool}
    (h : Agree x y 5) (f : Five y a b c d e) : Five x a b c d e := by
  unfold Five
  rw [h 0 (by decide),h 1 (by decide),h 2 (by decide),h 3 (by decide),h 4 (by decide)]
  exact f

theorem verified (a b : Bool) (u : Nat) (v : Bool) : Verified (seed a b u) a b v := by
  have h := known a b u
  have p : Agree (probe (seed a b u) v) (probe (head a b) v) 136 :=
    changeOf (words 8 h) 0 v
  obtain ⟨a₁,a₂,a₃,a₄,a₅,a₆⟩ := table a b v
  exact ⟨same (words 7 (h.smaller (by decide))) a₁,same (words 8 (h.smaller (by decide))) a₂,
    cleanOf p (by decide) a₃,same (approach 0 p (by decide)) a₄,
    same (words 11 (h.smaller (by decide))) a₅,same (words 20 (h.smaller (by decide))) a₆⟩

end Rule30.Quick.LampEcho.Adder
