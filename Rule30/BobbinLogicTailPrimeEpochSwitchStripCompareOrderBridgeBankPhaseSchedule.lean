import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankPhaseVisit

/-! The selection uses only the reference row. Choosing which old
target to inspect gives either polarity of the output. The dates
are observations, never inputs to the evolution. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Phase
open Carrier (ray sample)
open Trio (bit)

def start (n t : Nat) := max (thresholdAt n) t+position n

def visit (n t : Nat) := search (position n) (start n t) (span n)

def control (n t : Nat) := sample (input false) (visit n t) (↑(position n)-2)

def select (n t : Nat) (r : Bool) :=
  if sample (input false) (visit n t) (position n)=r then visit n t
  else visit n t+span n

variable {n : Nat}

theorem chosen (l : 0<n) (t : Nat) :
    start n t≤visit n t ∧ visit n t<start n t+span n ∧
    Hit (position n) (visit n t) (bit (input false) (position n) (visit n t)) (control n t) := by
  have b : thresholdAt n≤start n t := by unfold start;omega
  obtain ⟨a,r,z⟩ := finds (existsRise (paired false l) b)
  rw [control,Carrier.sample_eq]
  exact ⟨a,r,hit (paired false l) (Nat.le_trans b a) z⟩

theorem selected (l : 0<n) (t : Nat) (r : Bool) :
    start n t≤select n t r ∧ select n t r<start n t+2*span n ∧
    Hit (position n) (select n t r) r (control n t) := by
  obtain ⟨a,b,g⟩ := chosen l t
  rw [select,Carrier.sample_eq]
  split
  · rename_i e
    have f : bit (input false) (position n) (visit n t)=r := e
    rw [f] at g
    exact ⟨a,by omega,g⟩
  rename_i e
  have h := next (fun q => paired q l) (show thresholdAt n≤visit n t by unfold start at a;omega) g
  have f : (!bit (input false) (position n) (visit n t))=r :=
    (show ∀a b : Bool,a≠b → (!a)=b by decide) _ _ e
  rw [f] at h
  exact ⟨by omega,by omega,h⟩

theorem permanent (l : 0<n) (t : Nat) (r : Bool) (k : Nat) :
    Hit (position n) (select n t r+2*span n*k) r (control n t) := by
  obtain ⟨a,_,b⟩ := selected l t r
  unfold start at a
  have p := fun q => paired q l
  induction k with
  | zero => simpa only [Nat.mul_zero,Nat.add_zero] using b
  | succ k ih =>
    rw [Nat.mul_succ,show select n t r+(2*span n*k+2*span n)=
      select n t r+2*span n*k+span n+span n by omega]
    have c := next p (by omega) ih
    have e := next p (by omega) c
    rwa [Bool.not_not] at e

def copyAt (n t : Nat) := select n t (control n t)

theorem copied (l : 0<n) (t k : Nat) (q : Bool) :
    let v := copyAt n t+2*span n*k
    bit (input q) (position n) v=control n t ∧
    source (input q) v (position n)=(q ^^ control n t) ∧
    bit (input q) (position n) (v+1)=q := by
  obtain ⟨a,_,b,c⟩ := permanent l t (control n t) k q
  exact ⟨a,b,c.trans ((show ∀u v : Bool,(v ^^ (u ^^ v))=u by decide) _ _)⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Phase
