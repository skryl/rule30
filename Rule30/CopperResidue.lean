import Rule30.CopperUnique
import Rule30.CopperFlag

/-! Delay an operation by whole periods of a retained Queue ray.
The waiting time can land in any of the 533 possible far-west
phases and still retain exactly the same upper observation. -/
namespace Rule30.Copper
open Rotor.Front.Pair.Compass
open CTS (Program)
open Pulse (Word)
open Queue (Panel launch)

theorem multiply (m : Nat) (a : Int) :
    ∃ n<533, (↑(2^m*n:Nat):Int)%533=a%533 := by
  induction m generalizing a with
  | zero => exact ⟨(a%533).toNat,by omega,by rw [Nat.pow_zero,Nat.one_mul];omega⟩
  | succ m ih =>
    obtain ⟨n,v,h⟩ := ih (267*a)
    refine ⟨n,v,?_⟩
    rw [Nat.pow_succ,Nat.mul_comm (2^m),Nat.mul_assoc]
    omega

variable (p : Program)

theorem power (m : Nat) : ∃ v, (Queue.panel p).P*2^m=2^v := by
  change ∃ v, 2*2^((Queue.data p).length+2-3)*2^4*2^m=2^v
  rw [Nat.mul_comm 2 (2^_),←Nat.pow_succ,←Nat.pow_add,←Nat.pow_add]
  exact ⟨_,rfl⟩

def label (k D : Nat) := phaseKey (arrival p k D) (raw p D) 4

theorem resolve (k D : Nat) (s : Int) :
    ∃ n<533, label p k (D+2^(k+1)*n)=s%533 := by
  obtain ⟨m,w⟩ := power p (k+1)
  obtain ⟨n,v,h⟩ := multiply m (40*((Queue.panel p).tap k+133-s)-↑(raw p D))
  refine ⟨n,v,?_⟩
  unfold label phaseKey arrival port raw
  rw [Nat.mul_add,←Nat.mul_assoc,w]
  unfold raw at h
  omega

theorem revisit (k D n : Nat) :
    label p k (D+2^k*(533*n))=label p k D := by
  have a : raw p (D+2^k*(533*n))=raw p D+533*(raw p (2^k)*n) := by
    unfold raw
    rw [Nat.mul_add,←Nat.mul_assoc _ _ (533*n),Nat.mul_left_comm _ 533]
  unfold label phaseKey arrival port
  rw [a]
  omega

theorem again (q : Panel) (s k D n : Nat) :
    q.after (q.stream s) (D+2^k*n) (q.tap k)=
      (q.after (q.stream s) D (q.tap k) ^^ decide (n%2=1)) := by
  rw [q.clock,q.clock,←Nat.add_assoc,q.stride]

end Rule30.Copper
