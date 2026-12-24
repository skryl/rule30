import Rule30.CounterBranchRelayPacked

/-! A bit mask certifies the same prefix for two rows or times, including the infinite west. A second toggle gives a genuine infinite clock. An intervening high on each column forces its position for every eastern continuation. -/
namespace Rule30.CounterBranch.Relay
open Carrier (Agree ray)
open Transit.Wake
open WriteChain.Bank.ForkCheck (pulse mask)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

variable {v w a b s t p j i : Nat}

theorem same (x : holds v s a) (y : holds w t b) (d : s%6=t%6)
    (e : before a j=before b j) (l : j≤22509) :
    Agree (↑j-1) (ray (row v) s) (ray (row w) t) := by
  intro k h
  by_cases g : k< -134
  · rw [phase v s _ (by omega),phase w t _ (by omega),d]
  have f := congrArg (fun u => Nat.testBit u (k+134).toNat) e
  simp only [before,Nat.testBit_and,chop,decide_eq_true (show (k+134).toNat<j+134 by omega),
    Bool.and_true,x (k+134).toNat (by omega),y (k+134).toNat (by omega),
    show (↑(k+134).toNat:Int)-134=k by omega] at f
  exact f

theorem rail (x : holds v s a) (m : s%6=0) (d : p%6=0) (z : 0<p)
    (l : j≤22501) (e : split a p j=true) : Rail (ray (row v) s) p j := by
  simp only [split,Bool.and_eq_true,beq_iff_eq] at e
  have f := same (several x m p) x (by omega) e.1 (by omega)
  rw [Carrier.add] at f
  apply resolve f z
  intro g
  have h := g _ (Int.le_refl _)
  rw [←Carrier.add,←Carrier.add,←Carrier.add,read (several x m _) (show j≤22508 by omega),
    read (several x m _) (show j≤22508 by omega)] at h
  have r := e.2
  rw [h,Bool.xor_self] at r
  contradiction

theorem signal (u : (seen a p).testBit i=true) : ∃t : Nat,t<p ∧ (small a t).testBit i=true := by
  induction p with
  | zero => simp [seen] at u
  | succ p ih =>
    rw [seen,Nat.testBit_or,Bool.or_eq_true] at u
    rcases u with b|b
    · exact ⟨p,by omega,b⟩
    obtain ⟨k,l,g⟩ := ih b
    exact ⟨k,by omega,g⟩

theorem forced (x : holds v s a) (m : s%6=0) (h : Rail (ray (row v) s) p j)
    (u : i<j) (l : j≤22501) (e : path a p i j=true) :
    Path (ray (row v) s) p i j := by
  refine ⟨h,by omega,?_⟩
  intro k lo hi
  simp only [path,beq_iff_eq] at e
  have f := congrArg (fun u => Nat.testBit u (k+134).toNat) e
  simp only [Nat.testBit_and,Nat.testBit_or,chop,
    decide_eq_false (show ¬ (k+134).toNat<i+134 by omega),
    decide_eq_true (show (k+134).toNat<j+133 by omega),Bool.and_true,Bool.or_false] at f
  obtain ⟨t,b,c⟩ := signal f
  rw [several x m t _ (by omega),show (↑(k+134).toNat:Int)-134=k by omega,Carrier.add] at c
  exact ⟨t,b,c⟩

end Rule30.CounterBranch.Relay
