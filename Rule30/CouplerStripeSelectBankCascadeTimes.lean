import Rule30.CouplerStripeSelectBankCascadeTrials

/-! The four trials have identical launch and arrival times
up to translation, with the same complete western histories. All
sender signals coincide or all are complemented. -/
namespace Rule30.WriteChain.Select.Bank.Cascade
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray Agree)
open Strip.Head.Train.Compare.Order.Bridge.Bank.Rail (tracking)

attribute [local irreducible] Carrier.ray first leave index

variable {x : Row} {s t n : Nat} {q : Bool}

theorem departMany (h : Loaded x s) (l : settledAt x s n≤t) (k : Nat) :
    leave x s (t+interval n*k) n=leave x s t n+interval n*k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,shift h (by omega),ih,Nat.add_assoc]

theorem arriveMany (h : Loaded x s) (l : settledAt x s n≤t) (k : Nat) :
    arrive x s (t+interval n*k) n=arrive x s t n+interval n*k := by
  rw [arrive,arrive,departMany h l]
  omega

theorem lowerMany (h : Loaded x s) (l : settledAt x s n≤t) (k : Nat)
    {i : Nat} (r : i<n) : issued x s (t+interval n*k) i=issued x s t i := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,lower h (by omega) r,ih]

theorem durations (h : Loaded x s) (l : settledAt x s n≤t) (k : Nat) :
    duration x s (t+interval n*k) n=duration x s t n := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,durationShift h (by omega),ih]

theorem trackMany (h : Loaded x s) (n k : Nat) :
    ∃e,tracking x (wake x s n) (index x s n) (interval n*k) e := by
  induction k with
  | zero => exact ⟨false,fun _ _ => ⟨fun _ _ => rfl,(Bool.xor_false _).symm⟩⟩
  | succ k ih =>
    obtain ⟨e,f⟩ := ih
    refine ⟨!e,fun t a => ?_⟩
    obtain ⟨b,c⟩ := f t a
    obtain ⟨u,v⟩ := track h n (t+interval n*k) (by omega)
    rw [Nat.mul_succ,←Nat.add_assoc]
    exact ⟨fun i w => (u i w).trans (b i w),by rw [v,c,Bool.xor_assoc,Bool.xor_true]⟩

theorem sameWest (h : Loaded x s) (l : settledAt x s n≤t) (k : Nat)
    (e : command x s (t+interval n*k) n=q) :
    tracking x (wake x s n) (index x s n) (interval n*k) (command x s t n ^^ q) := by
  have y := late h t n
  obtain ⟨z,f⟩ := trackMany h n k
  have p : command x s (t+interval n*k) n=(command x s t n ^^ z) := by
    rw [command,departMany h l]
    exact (f _ (by unfold settledAt at l;omega)).2
  rw [←e,p,←Bool.xor_assoc,Bool.xor_self,Bool.false_xor]
  exact f

theorem phaseMany (n k : Nat) (p : t%4=3) : (t+interval n*k)%4=3 := by
  rw [Nat.add_mod,Nat.mul_mod,fourth,p,Nat.zero_mul]

end Rule30.WriteChain.Select.Bank.Cascade
