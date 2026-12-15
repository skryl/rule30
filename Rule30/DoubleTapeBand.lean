import Rule30.DoubleTapeGappedPair

/-! Conservative propagation of a known finite word under an arbitrary
upper continuation. When its final bit is one, the last OR gate that
touches the unknown continuation has a forced output. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Direction.Gapped
open Ruler

structure Band where
  width : Nat
  word : Nat

def Band.next (b : Band) : Band :=
  ⟨b.width-(if b.word.testBit (b.width-1) then 1 else 2),E b.word⟩

def Band.after (b : Band) : Nat → Band
  | 0 => b
  | t+1 => b.next.after t

def Band.flip (b : Band) (k : Nat) : Band := ⟨b.width,b.word ^^^ 2^k⟩

def Band.Has (b : Band) (x : Row) (j : Int) := Fits x j b.width b.word

def Band.Shows (b : Band) (k : Nat) (bit : Bool) :=
  k<b.width ∧ b.word.testBit k=bit

instance (b : Band) (k : Nat) (bit : Bool) : Decidable (b.Shows k bit) := by
  unfold Band.Shows
  infer_instance

variable {x : Row} {j : Int} {b : Band}

theorem Band.Has.step (h : b.Has x j) : b.next.Has (frame x 1) j := by
  intro i hi
  rw [tick,Band.next,E_bit,show j+↑i+1=j+↑(i+1:Nat) by omega,
    show j+↑i+2=j+↑(i+2:Nat) by omega]
  change i < b.width-(if b.word.testBit (b.width-1) then 1 else 2) at hi
  have lo : i+1<b.width := by split at hi <;> omega
  rw [h i (by omega),h _ lo]
  by_cases big : i+2<b.width
  · rw [h _ big]
  have e : b.word.testBit (i+1)=true := by
    rw [show i+1=b.width-1 by omega]
    split at hi
    · assumption
    omega
  rw [e,Bool.true_or,Bool.true_or]

theorem Band.Has.run (h : b.Has x j) (t : Nat) : (b.after t).Has (frame x t) j := by
  induction t generalizing x b with
  | zero => rw [Band.after,Ruler.origin];exact h
  | succ t ih => rw [Band.after,Nat.add_comm,add];exact ih h.step

theorem Band.Has.toggle (h : b.Has x j) (k : Nat) :
    (b.flip k).Has (toggleCell x (j+k)) j := by
  intro i hi
  rw [toggleCell,h _ hi,Band.flip,Nat.testBit_xor,Nat.testBit_two_pow]
  simp only [show j+↑i=j+↑k ↔ k=i by omega]

theorem Band.Has.showBit {k : Nat} {bit : Bool} (h : b.Has x j) (v : b.Shows k bit) :
    x (j+k)=bit := (h _ v.1).trans v.2

/-- An even return at ray j restores 3m further cells after 4^m passes. -/
theorem density {t : Nat} (h : Returns x j t) (even : t%2=0) (m : Nat) :
    Returns x (j-3*m) (t*4^m) := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
    rw [Nat.pow_succ,←Nat.mul_assoc,show j-3*↑(m+1:Nat)=j-3*m-3 by omega]
    exact fourReturns ih (by rw [Nat.mul_mod,even];simp)

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Direction.Gapped
