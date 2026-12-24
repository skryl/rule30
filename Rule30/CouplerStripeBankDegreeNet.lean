import Rule30.CouplerStripeBankDegreeCommon

/-! At every rank and at any settled phase, the change over a full four-tick instruction is a fixed truth table of lower current taps. Repeating the instruction an odd number of times preserves its top coefficient. -/
namespace Rule30.WriteChain.Bank.Degree
open Carrier (Agree ray)
open Strip.Head.Train.Compare.Order.Bridge.Bank
open Strip.Head.Train.Compare.Order.Bridge.Bank.Relay (slot record)
open Plan.Packed (ones ones_bit)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

def difference (x : Row) (n u k : Nat) := value x n u ^^ value x n (u+k)
def block (x : Row) (s n k : Nat) (w : Word) := difference x n (atWord x s n w) k

theorem subset (x : Row) (s n k : Nat) : uses n (block x s n k) := by
  intro w z g
  rw [block,block,atWord,atWord,dependsOn x s w z n g]

variable {x : Row} {s u n : Nat}

theorem sameChange (h : splitAtOne x) (p : ready x n≤s) (q : ready x n≤u)
    (e : Agree (↑(rank x n)-1) (ray x s) (ray x u)) (k : Nat) :
    difference x n s k=difference x n u k := by
  induction k with
  | zero => simp [difference]
  | succ k ih =>
    have g := e.after k
    rw [←Carrier.add,←Carrier.add] at g
    have r : control x n (s+k)=control x n (u+k) := g _ (by omega)
    rw [difference,difference,←Nat.add_assoc,←Nat.add_assoc,
      localWrite h (by omega : ready x n≤s+k),localWrite h (by omega : ready x n≤u+k),r,
      ←Bool.xor_assoc,←Bool.xor_assoc]
    exact congrArg (fun v => v ^^ control x n (u+k)) ih

theorem evolution (h : splitAtOne x) (p : ready x n≤s) (q : ready x n≤u)
    (e : s%4=u%4) (k : Nat) :
    observe x (u+k) n=(observe x u n ^^ block x s n k (observe x u)) := by
  have r := set h s (observe x u) n p
  have a : ready x n≤atWord x s n (observe x u) := Nat.le_trans p (Nat.le_add_right _ _)
  have g := identical h (by unfold atWord;omega) q a (fun i b => (r i b).symm)
  rw [block,←sameChange h q a g k,difference]
  exact (show ∀a b : Bool,b=(a ^^ (a ^^ b)) by decide) _ _

theorem jump (h : splitAtOne x) (p : ready x n≤s) (k : Nat) :
    tab x (s+4*k) n (value x n)=(tab x s n (value x n) ^^ decide (k%2=1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have l : ready x n≤s+4*k := by omega
    have a := high h l
    have b : decide ((k+1)%2=1)=(!decide (k%2=1)) := by
      by_cases v : k%2=1
      · rw [decide_eq_true v,decide_eq_false (by omega)]
        rfl
      rw [decide_eq_false v,decide_eq_true (by omega)]
      rfl
    rw [Nat.mul_succ,←Nat.add_assoc,b]
    rw [ih] at a
    exact (show ∀a b c : Bool,((a ^^ b) ^^ c)=true → c=(a ^^ !b) by decide) _ _ _ a

theorem coefficient (h : splitAtOne x) (p : ready x n≤s) (k : Nat) :
    parity n (block x s n (4*k))=decide (k%2=1) := by
  have a := jump h p k
  rw [offset] at a
  unfold block difference
  rw [linear]
  change (tab x s n (value x n) ^^ tab x s n (fun v => value x n (v+4*k)))=_
  rw [a]
  exact (show ∀a b : Bool,(a ^^ (a ^^ b))=b by decide) _ _

end Rule30.WriteChain.Bank.Degree
