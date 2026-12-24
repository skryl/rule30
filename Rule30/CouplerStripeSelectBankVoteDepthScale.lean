import Rule30.CouplerStripeSelectBankVoteDepthLocal

/-! The matching eastern block extends west by at least one
cell for each doubling. A marker exists beyond that block in the
same finite-seed trajectory. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Depth
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right Shared Cycle)
attribute [local irreducible] Switch.Register.right

def period (m : Nat) := 8192*2^m

def field (p : Bool) (m : Nat) := right (base p) (period m)

def rank (m : Nat) := 2*2^m

theorem positive (m : Nat) : 0<period m := by
  have h : 0<2^m := Nat.pow_pos (by decide)
  unfold period
  omega

theorem fieldEq (p : Bool) (m : Nat) : field p m=epoch p (rank m) := by
  rw [field,epoch,period,rank,show 8192*2^m=4096*(2*2^m) by omega]

theorem unshifted (p : Bool) (m : Nat) : bit p (rank m)=p := by
  rw [bit,odd,rank,decide_eq_false (by omega),Bool.xor_false]

theorem marked (p : Bool) (m : Nat) :
    Cycle (base p) (-4-↑m) (period m) := (resets p).extend m

theorem origin (p : Bool) (i : Int) (l : i<0) : base p i=false := by
  rw [base,seed,if_neg (by omega)]

theorem beyond (p : Bool) (m : Nat) :
    ∃k a,k≤period m ∧ spot k a< -4-↑m ∧ Gap (field p m) k a := by
  have l : 0<rank m := by
    have e : 0<2^m := Nat.pow_pos (by decide)
    unfold rank
    omega
  obtain ⟨k,a,u,g⟩ := existsGap p (rank m) l
  rw [←fieldEq] at g
  refine ⟨k,a,by unfold rank at u;unfold period;omega,?_,g⟩
  have y := g.mark
  have f := nearSpot k a
  have h := g.size
  by_cases e : spot k a< -4-↑m
  · exact e
  rw [field,marked p m _ (by omega),origin _ _ (by omega)] at y
  contradiction

variable {p a : Bool} {m k : Nat} {x : Row}

theorem localScan (g : Gap (field p m) k a) (e : Shared (slot k+1) x (field p m)) :
    Scan x p k a := by
  rw [fieldEq] at g e
  have b := nearby g e
  rw [unshifted] at b
  exact b

theorem prefixCycle (g : Gap (field p m) k a) :
    Cycle (base p) (spot k a+1) (period m) := by
  intro i l
  by_cases v : 0≤i
  · exact marked p m i (by omega)
  exact (g.clear i (by omega) (by omega)).trans (origin p i (by omega)).symm

theorem alignment (g : Gap (field p m) k a) :
    Cycle (base p) (slot k+1) (4*period m) := by
  have f : Cycle (base p) (spot k a) (period m*2) := (prefixCycle g).double
  have h : Cycle (base p) (spot k a-1) (period m*2*2) := by
    apply Cycle.double
    rwa [Int.sub_add_cancel]
  have e := nearSpot k a
  rw [show 4*period m=period m*2*2 by omega]
  exact fun i l => h i (by unfold slot at l;omega)

end Rule30.WriteChain.Select.Bank.Vote.Depth
