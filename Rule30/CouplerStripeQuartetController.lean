import Rule30.CouplerStripeQuartetCover
import Rule30.CouplerStripeQuartetRaw

/-! The state under control is exactly eight cells east of the
tap in the moving frame. Every command is issued within a common
length bound starting at any tick. -/
namespace Rule30.WriteChain.Quartet
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray)

def word (x : Row) (k : Int) (t : Nat) := (ray x t (k+6),ray x t (k+7))
def target (x : Row) (k : Int) (t : Nat) := ray x t (k+8)
def memory (x : Row) (k : Int) (t : Nat) := ray x t (k+9)

def Writes (x : Row) (k : Int) (P s : Nat) : Prop :=
  ∀u,s≤u → ∀a b : Bool,∃t,u<t ∧ t≤u+2*P+18 ∧ word x k t=(a,b)

theorem power (i : Nat) :
    (2*2^i)%6=2 ∨ (2*2^i)%6=4 := by
  induction i with
  | zero => decide
  | succ n ih => rw [Nat.pow_succ,←Nat.mul_assoc];omega

variable {x : Row} {k : Int} {s t P : Nat}

theorem Source.complete (h : Source x s k P) (z : P%6=2 ∨ P%6=4) :
    Writes x k P s := by
  intro u l a b
  let w := fun t => cells x k (u+t+1)
  let q := fun t => ray x (u+t) k
  have v (i : Nat) : w (i+1)=move (w i) (q i) := by
    rw [show w (i+1)=cells x k (u+i+1+1) by unfold w;rw [←Nat.add_assoc]]
    exact h.moves (by omega)
  have r (i : Nat) : q (i+P)=(!q i) := by
    unfold q
    rw [←Nat.add_assoc,h.flips _ (by omega)]
  obtain ⟨i,g,o⟩ := cover v r z (digit a b)
  unfold w cells at o
  rw [last] at o
  have j := exactDigit _ _ _ _ o
  exact ⟨u+i+1,by omega,by omega,Prod.ext j.1 j.2⟩

theorem raw (x : Row) (k : Int) (t : Nat) (a b : Bool) :
    word x k t=(a,b) ↔ run x t (k+6-↑t)=a ∧ run x t (k+7-↑t)=b := by
  rw [word,Prod.mk.injEq]
  rfl

end Rule30.WriteChain.Quartet
