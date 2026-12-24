import Rule30.CouplerStripeSwitchRoute

/-! Each seven-tick interval updates the same selected memory.
The prior value participates in the update on every repetition. -/
namespace Rule30.WriteChain.Switch
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray)

def fold (w t : Nat) : Nat → Bool
  | 0 => false
  | n+1 => fold w t n ^^ bit w (t+n)

theorem counts {x : Row} {k j : Int} {s t b : Nat}
    (p : First x k j s b) (l : s≤t) (n : Nat) :
    ray x (t+n) j=(ray x t j ^^ fold b t n) := by
  induction n with
  | zero => simp [fold]
  | succ n ih =>
    rw [←Nat.add_assoc,p.write (by omega),ih,fold,Bool.xor_assoc]

theorem residue (w t v n : Nat) (a : t%7=v%7) : fold w t n=fold w v n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [fold,fold,ih,bit,bit,show (t+n)%7=(v+n)%7 by omega]

theorem parity (m : Input) (t : Nat) : fold (control m) t 7=m.answer := by
  have a (i : Fin 7) : fold (control m) i.val 7=m.answer := by
    unfold control
    cases m.near <;> cases m.answer <;> decide +revert +kernel
  rw [residue _ t (t%7) _ (by omega)]
  exact a ⟨t%7,by omega⟩

variable {m : Input} {x : Row} {t : Nat}

theorem update (h : m.Ready x) (l : 1900≤t) :
    ray x (t+7) m.output=(ray x t m.output ^^ m.answer) := by
  rw [counts (addressed h) l,parity]

theorem iterate (h : m.Ready x) (l : 1900≤t) (n : Nat) :
    ray x (t+7*n) m.output=(ray x t m.output ^^ (m.answer && decide (n%2=1))) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,update h (by omega),ih,Bool.xor_assoc]
    rcases (show n%2=0 ∨ n%2=1 by omega) with a|a
    · rw [a,show (n+1)%2=1 by omega];simp
    rw [a,show (n+1)%2=0 by omega];simp

theorem resultAt (h : m.Ready x) (l : 1900≤t) :
    ray x (t+7) m.output≠ray x t m.output ↔ m.answer=true := by
  rw [update h l]
  exact (show ∀a b : Bool,(a ^^ b)≠a ↔ b=true by decide) _ _

end Rule30.WriteChain.Switch
