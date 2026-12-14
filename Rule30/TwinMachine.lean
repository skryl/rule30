import Rule30.TwinLoad

/-!
A bank of independently chosen operands and enables. On three real
samples the same operand ray holds the operand, its complement, and
an XOR with the previous packet's answer. The separate enable ray
controls the final write.
-/
namespace Rule30.Twin
open RingScan

def gates (s : Tape) : Program := fun k => ⟨true,true,!s k⟩
def boot (h e s : Tape) (n : Nat) (v : Bool) := load (gates s) h e n v

def runBit (h e s : Tape) (v : Bool) : Nat → Bool
  | 0 => v
  | k+1 => (((runBit h e s v k ^^ h k) && !e k) ^^ s k)

def masks (h e m d : Tape) : Masks := fun k => ⟨h k,e k,m k,d k⟩

variable (h e s m d : Tape) (v : Bool) {n k : Nat}

theorem executed (k : Nat) : reduce (gates s) h e v k=runBit h e s v k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [reduce,ih,runBit]
    simp [gates,Op.diff]

theorem after (p : Program) (t : Masks) (a : k<n) :
    atTime (load p h e n v) (date₁ n) (index k+7)=h k ∧
    atTime (load p h e n v) (date₁ n) (index k+20)=e k ∧
    read₃ p t n v (index k+7)=((t k).second ^^ !carry p t v k) := by
  rw [prepared₁ _ _ _ _ (site a (by decide)),prepared₁ _ _ _ _ (site a (by decide)),
    one,edit_first _ _ a (by decide),edit_first _ _ a (by decide)]
  exact ⟨rfl,rfl,thirdB _ _ _ a⟩

theorem unedited (a : k<n) :
    let x := boot h e s n v
    let i := index k+7
    x i=(!h k) ∧ x (index k+20)=e k ∧
    atTime x (date₁ n) i=h k ∧ atTime x (date₁ n) (index k+20)=e k ∧
    atTime x (date₂ n) i=(!h k) ∧ atTime x (date₂ n) (index k+26)=(!e k) ∧
    atTime x (date₃ n) i=(runBit h e s v k ^^ h k) ∧
    atTime x (date₃ n) (index k+41)=runBit h e s v (k+1) := by
  let t := early (gates s) h e
  have f := physical (gates s) t v a
  have g := raw_load (gates s) h e v a
  have q := after h e v (gates s) t a
  dsimp only [boot]
  rw [prepared₂ _ _ _ _ (site a (by decide)),prepared₂ _ _ _ _ (site a (by decide)),
    prepared₃ _ _ _ _ (site a (by decide)),loaded_value _ _ _ _ a,executed]
  have u : read₃ (gates s) t n v (index k+7)=(runBit h e s v k ^^ h k) := by
    rw [q.2.2,show carry (gates s) t v k=runBit h e s v k from
      (early_carry _ _ _ _ k).trans (executed _ _ _ _ k)]
    change ((!h k) ^^ !runBit h e s v k)=_
    cases h k <;> cases runBit h e s v k <;> rfl
  refine ⟨?_,?_,q.1,q.2.1,f.equalB,?_,u,rfl⟩
  · rw [g.1];simp [gates]
  · rw [g.2];simp [gates,Op.diff]
  rw [show early (gates s) h e=t by rfl,f.branch]
  simp [gates,t,early,Op.diff]

theorem actual_gate (a : k<n) :
    let x := boot h e s n v
    atTime x (date₃ n) (index k+41)=
      ((atTime x (date₃ n) (index k+7) && atTime x (date₂ n) (index k+26)) ^^ s k) := by
  have r := (unedited h e s v a).2.2.2.2.2
  dsimp only
  rw [r.2.2,r.2.1,r.1,runBit]

end Rule30.Twin
