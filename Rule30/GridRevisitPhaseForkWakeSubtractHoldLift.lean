import Rule30.GridRevisitPhaseForkWakeSubtractHoldDense

/-!
One earlier wait on the request line equals 135 shorter cycles.
Since 135 is odd, any finite precision on the short clock can be
matched exactly by the request line. This is a comparison theorem,
not a requirement to run an auxiliary orbit.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Subtract.Delay.Hold.Dense
open Arithmetic (Tape Agree Unitriangular iterate)
open Loop (due)
set_option maxRecDepth 4500
set_option maxHeartbeats 3500000

theorem lift (k n : Nat) : ∃a b,135*a=k+2^n*b := by
  induction n with
  | zero => exact ⟨k,134*k,by omega⟩
  | succ n ih =>
    obtain ⟨a,b,h⟩ := ih
    by_cases l : b%2=0
    · refine ⟨a,b/2,?_⟩
      rw [Nat.pow_succ,Nat.mul_assoc,show 2*(b/2)=b by omega,h]
    refine ⟨a+2^n,(b+135)/2,?_⟩
    rw [Nat.pow_succ,Nat.mul_assoc,show 2*((b+135)/2)=b+135 by omega,
      Nat.mul_add,Nat.mul_add,show 2^n*135=135*2^n by omega]
    omega

theorem rank (i m n : Nat) : ∃a b,135*offset i a=offset i m+2^n*b := by
  obtain ⟨r,s,h⟩ := lift (2*m+1) (n+1)
  rw [Nat.pow_succ,Nat.mul_right_comm (2^n) 2 s] at h
  have e : 2*(r/2)+1=r := by omega
  have z (b : Nat) : offset i b=2^i*(2*b+1) := by
    unfold offset;rw [Nat.pow_succ,Nat.mul_add,Nat.mul_one,←Nat.mul_assoc];omega
  refine ⟨r/2,2^i*s*2,?_⟩
  rw [z,z,e,Nat.mul_left_comm 135,h,Nat.mul_add,←Nat.mul_assoc (2^i),
    Nat.mul_left_comm (2^i),Nat.mul_assoc (2^n)]

theorem advance (m n : Nat) (u : Tape) :
    flow late (272*m+n) u=flow late n (flow late (272*m) u) := by
  apply roll
  intro i
  simp only [Delay.input,late,idleClock,Table.clock,
    show (603+(due 0+(272*m+i)))%68=(603+(due 0+i))%68 by omega]

theorem iterate_short (m : Nat) (u : Tape) :
    flow late (272*m) u=iterate (flow late 272) m u := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Nat.mul_succ,advance,ih,iterate]

theorem long (k : Nat) : seen k=snapshot (135*k) := by
  rw [seen,snapshot,show due k=due 0+36720*k by unfold due;omega,
    split 0,base,recover,show 36720*k=272*(135*k) by omega]

theorem agree {a b k n : Nat} (h : 135*a=k+2^n*b) : Agree n (seen a) (snapshot k) := by
  rw [long,h,snapshot,snapshot,Nat.mul_add 272,Nat.add_comm (272*k),advance]
  apply (law First.pad.guide 14).preserve
  apply (law late (272*k)).preserve
  rw [iterate_short]
  exact (law late 272).repeats n b target

end Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Subtract.Delay.Hold.Dense
