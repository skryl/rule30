import Rule30.CouplerStripeBankDegreeQuarter

/-! A triangular change of coordinates preserves parity of a truth table. Earlier and current raw register words are related by just such a change. -/
namespace Rule30.WriteChain.Bank.Degree
open Carrier (Agree ray)
open Strip.Head.Train.Compare.Order.Bridge.Bank
open Strip.Head.Train.Compare.Order.Bridge.Bank.Relay (slot record)
open Plan.Packed (ones ones_bit)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

def uses (n : Nat) (f : Table) := ∀w z : Word,(∀i,i<n → w i=z i) → f w=f z

def relabel (t u : Nat) (w : Word) (i : Nat) := w i ^^ Projection.correction t i w u

theorem substitute {n : Nat} {f : Table} (h : uses (n+1) f)
    (t u : Nat) (w : Word) (b : Bool) :
    f (relabel t u (slot w n b))=
    f (slot (relabel t u w) n (b ^^ Projection.correction t n w u)) := by
  apply h
  intro i l
  have a : Projection.correction t i (slot w n b) u=Projection.correction t i w u :=
    Projection.depends (fun j v => if_pos (by omega))
  rw [relabel,a,slot,slot]
  by_cases e : i<n
  · rw [if_pos e,if_pos e]
    rfl
  rw [if_neg e,if_neg e,show i=n by omega]

def contract (n : Nat) (f : Table) (w : Word) :=
  f (slot w n false) ^^ f (slot w n true)

theorem restrict {n : Nat} {f : Table} (h : uses (n+1) f) :
    uses n (contract n f) := by
  intro w z a
  have e (b : Bool) : f (slot w n b)=f (slot z n b) := by
    apply h
    intro i _
    unfold slot
    split
    · exact a _ (by assumption)
    rfl
  rw [contract,contract,e,e]

theorem permute (n : Nat) (t u : Nat) (f : Table) (h : uses n f) :
    parity n (fun w => f (relabel t u w))=parity n f := by
  induction n generalizing f with
  | zero =>
    rw [parity,parity]
    exact h _ _ (fun j l => by omega)
  | succ n ih =>
    change parity n (fun w => f (relabel t u (slot w n false)) ^^ f (relabel t u (slot w n true)))=
      parity n (contract n f)
    rw [←ih _ (restrict h)]
    congr 1
    funext w
    dsimp only [contract]
    rw [substitute h,substitute h]
    cases Projection.correction t n w u
    · simp
    simp [Bool.xor_comm]

theorem depends (t i u k : Nat) : uses i (delta t i u k) :=
  fun _ _ e => lowerOnly e

end Rule30.WriteChain.Bank.Degree
