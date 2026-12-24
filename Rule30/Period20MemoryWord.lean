import Rule30.Ruler

/-! One-sided propagation on a finite window. When the easternmost known bit is high, the adjacent update is independent of its other neighbor. -/
namespace Rule30.Period20.Memory
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1800000

theorem evolve (x : Row) (t : Nat) (j : Int) :
    frame x (t+1) j=(frame x t j ^^ (frame x t (j+1) || frame x t (j+2))) := by
  rw [frame,run,step,localRule]
  rw [show j+↑(t+1:Nat)-1=j+↑t by omega,show j+↑(t+1:Nat)=j+1+↑t by omega,
    show j+1+↑t+1=j+2+↑t by omega]
  rfl

def nextWord (w : Nat) := w ^^^ ((w >>> 1) ||| (w >>> 2))

theorem bitStep (w i : Nat) :
    (nextWord w).testBit i=(w.testBit i ^^ (w.testBit (i+1) || w.testBit (i+2))) := by
  simp only [nextWord,Nat.testBit_xor,Nat.testBit_shiftRight,Nat.testBit_or,
    Nat.add_comm 1 i,Nat.add_comm 2 i]

structure Block where
  width : Nat
  bits : Nat

def Block.atSite (p : Block) (x : Row) (j : Int) : Prop :=
  ∀i : Nat,i<p.width → x (j+↑i)=p.bits.testBit i

def Block.step (p : Block) : Block :=
  let n := if p.bits.testBit (p.width-1) then p.width-1 else p.width-2
  ⟨n,nextWord p.bits % 2^n⟩

variable {p : Block} {x : Row} {j : Int}

theorem Block.advance (h : p.atSite x j) : p.step.atSite (frame x 1) j := by
  intro i hi
  have e : i+1<p.width ∧ (i+2<p.width ∨ (i+1=p.width-1 ∧ p.bits.testBit (i+1)=true)) := by
    simp only [Block.step] at hi
    split at hi
    · rename_i b
      refine ⟨by omega,?_⟩
      by_cases u : i+2<p.width
      · exact .inl u
      exact .inr ⟨by omega,by rwa [show i+1=p.width-1 by omega]⟩
    exact ⟨by omega,.inl (by omega)⟩
  rw [show p.step.bits=nextWord p.bits%2^p.step.width from rfl,Nat.testBit_mod_two_pow,
    decide_eq_true hi,Bool.true_and,bitStep,evolve x 0,Ruler.origin,
    h i (by omega),show j+↑i+1=j+↑(i+1:Nat) by omega,h _ e.1]
  rcases e.2 with a|⟨_,b⟩
  · rw [show j+↑i+2=j+↑(i+2:Nat) by omega,h _ a]
  rw [b,Bool.true_or,Bool.true_or]

def Block.after (p : Block) : Nat → Block
  | 0 => p
  | n+1 => (p.after n).step

theorem Block.run (h : p.atSite x j) (n : Nat) : (p.after n).atSite (frame x n) j := by
  induction n with
  | zero => rw [Ruler.origin];exact h
  | succ n ih => rw [Ruler.add,Block.after];exact Block.advance ih

/-- A shorter window can be read directly from the certified word. -/
theorem Block.read (h : p.atSite x j) {a w : Nat} (l : a+w≤p.width) :
    Block.atSite ⟨w,(p.bits >>> a)%2^w⟩ x (j+↑a) := by
  intro i hi
  change i<w at hi
  dsimp only
  rw [Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and,Nat.testBit_shiftRight,
    show j+↑a+↑i=j+↑(a+i:Nat) by omega,h _ (by omega)]

end Rule30.Period20.Memory
