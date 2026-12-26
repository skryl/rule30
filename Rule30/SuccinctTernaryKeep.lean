import Rule30.SuccinctTernaryStream
import Rule30.SuccinctTernaryWires

/-!
A product computed on the first record survives any number of
propagating records. A later, independently supplied input controls
the next carry. The compact tapes enclose the run between the same
two backgrounds for every length, including zero middle records.
-/
namespace Rule30.Succinct.Ternary
set_option Elab.async false
set_option maxHeartbeats 2700000
set_option maxRecDepth 4500
attribute [local irreducible] Rule30.run

namespace Keep

def ends (x z : Bool) (n : Nat) : Word := .join (.lit [x]) (.join (Word.zeros n) (.lit [z]))
def data (y : Bool) (n : Nat) : Word := .join (.lit [y]) (.copies n (.lit [true]))
def pad : Word := .lit []
def feed (x y z : Bool) (n : Nat) := streams (ends x z n) (data y n) pad

def code (x y z : Bool) (n : Nat) := encode (ends x z n) (data y n) pad

def tritOf (x : Bool) : Fin 3 := if x then 1 else 0

variable (x y z : Bool) (n : Nat)

theorem initial : feed x y z n 0=triple x y false := by
  simp [feed,streams,ends,data,pad,Word.bit,Word.lookup,Word.width]

theorem middle (j : Nat) (l : j<n) : feed x y z n (j+1)=triple false true false := by
  simp [feed,streams,ends,data,pad,Word.bit,Word.lookup,Word.width,Word.zeros,l,show j%1=0 by omega]

theorem finalRecord : feed x y z n (n+1)=triple z false false := by
  simp [feed,streams,ends,data,pad,Word.bit,Word.lookup,Word.width,Word.zeros]

theorem holds (j : Nat) (b : j≤n) : incoming (feed x y z n) (j+1)=tritOf (x && y) := by
  induction j with
  | zero =>
    rw [incoming,initial,incoming]
    cases x <;> cases y <;> rfl
  | succ j ih =>
    rw [incoming,middle x y z n j (by omega),ih (by omega)]
    cases x <;> cases y <;> rfl

theorem branch :
    incoming (feed x y z n) (n+2)=tritOf (x && y && z) ∧
    answer (feed x y z n) (n+1)=((x && y) ^^ z) := by
  rw [incoming,answer,holds _ _ _ _ _ (Nat.le_refl _),finalRecord]
  cases x <;> cases y <;> cases z <;> decide

theorem physical :
    let r := machine.explicit.row (code x y z n)
    (∀j≤n,Rule30.run r (14+122544*(j+1)) (-21-50738*↑(j+1:Nat))=(x && y)) ∧
    Rule30.run r (63061+122544*(n+1)) (-26126-50738*↑(n+1:Nat))=((x && y) ^^ z) ∧
    Rule30.run r (14+122544*(n+2)) (-21-50738*↑(n+2:Nat))=(x && y && z) := by
  have eq : machine.explicit.row (code x y z n)=start (feed x y z n) := installedRow _ _ _
  rw [eq]
  obtain ⟨a,b⟩ := branch x y z n
  have g : ∀t : Bool, decide (tritOf t=1)=t := by decide
  refine ⟨?_,(sum _ _).trans b,?_⟩
  · intro j l
    rw [(trit _ _).2.2,holds _ _ _ _ j l,g]
  · rw [(trit _ _).2.2,a,g]

end Keep
end Rule30.Succinct.Ternary
