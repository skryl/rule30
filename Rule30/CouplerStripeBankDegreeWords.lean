import Rule30.CouplerStripeBankDegreeResult

/-! A temporal truth table on an arbitrary orbit. Shifting the observation time and shifting the signal have equal total parity, even when the assignments are reordered. -/
namespace Rule30.WriteChain.Bank.Degree
open Carrier (Agree ray)
open Strip.Head.Train.Compare.Order.Bridge.Bank
open Strip.Head.Train.Compare.Order.Bridge.Bank.Relay (slot record)
open Plan.Packed (ones ones_bit)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

def tab (x : Row) (s n : Nat) (f : Nat → Bool) :=
  parity n (fun w => f (atWord x s n w))

theorem offset (x : Row) (s n u : Nat) (f : Nat → Bool) :
    tab x (s+u) n f=tab x s n (fun t => f (t+u)) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    unfold tab
    rw [halves,halves x s n (fun t => f (t+u))]
    have a := ih f
    have b := ih (fun t => f (t+span n))
    unfold tab at a b
    simp only [show ∀i : Nat,i+u+span n=i+span n+u from fun _ => by omega] at b
    rw [a,b]

def value (x : Row) (n s : Nat) := ray x s (rank x n)
def control (x : Row) (n s : Nat) := ray x s (↑(rank x n)-2)

variable {x : Row} {n s : Nat}

theorem high (h : splitAtOne x) (l : ready x n≤s) :
    (tab x s n (value x n) ^^ tab x (s+4) n (value x n))=true := by
  rw [offset,tab,tab,←linear,telescope]
  have e : value x n (s+span n)=(!value x n s) := (clock h n).flip s l
  rw [e]
  cases value x n s <;> rfl

theorem localWrite (h : splitAtOne x) (l : ready x n≤s) :
    value x n (s+1)=(value x n s ^^ control x n s) := by
  rw [value,value,control,Carrier.advance,(clock h n).guard l,localRule,Bool.false_or,
    Bool.xor_comm]

theorem one (h : splitAtOne x) (l : ready x n≤s) :
    tab x s n (control x n)=(tab x s n (value x n) ^^ tab x (s+1) n (value x n)) := by
  rw [offset,tab,tab,tab,←linear]
  congr 1
  funext w
  have a : ready x n≤atWord x s n w := Nat.le_trans l (Nat.le_add_right _ _)
  rw [localWrite h a]
  exact (show ∀a b : Bool,b=(a ^^ (a ^^ b)) by decide) _ _

theorem found (h : splitAtOne x) (l : ready x n≤s) :
    ∃d : Nat,d<4 ∧ tab x (s+d) n (control x n)=true := by
  apply Classical.byContradiction
  intro r
  have e (i : Nat) (b : i<4) :
      tab x (s+i) n (value x n)=tab x (s+i+1) n (value x n) := by
    have a : ready x n≤s+i := by omega
    apply (show ∀a b : Bool,(a ^^ b)≠true → a=b by decide)
    rw [←one h a]
    exact fun t => r ⟨i,b,t⟩
  have t := high h l
  have same : tab x s n (value x n)=tab x (s+4) n (value x n) :=
    (e 0 (by decide)).trans ((e 1 (by decide)).trans
      ((e 2 (by decide)).trans (e 3 (by decide))))
  rw [same,Bool.xor_self] at t
  contradiction

end Rule30.WriteChain.Bank.Degree
