import Rule30.CounterBranchRelayReceiver

/-! Compare opposite values of S on a common low input. Its first permanent effect can occur at the second selector itself or at the final digit. A clear removes its effect throughout the prefix. -/
namespace Rule30.CounterBranch.Relay
open Carrier (Agree ray)
open Transit.Wake
open WriteChain.Bank.ForkCheck (pulse mask)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

def firstChange (q r : Bool) (u : Nat) (j : Int) :=
  Agree (j-1) (ray (input q r false) u) (ray (input q r true) u) ∧
    ray (input q r false) u j≠ray (input q r true) u j

theorem persist (q r : Bool) (t : Nat) (l : time≤t)
    (a : ∃u : Nat,t≤u ∧
      ray (input q r false) u (common (q && r))≠ray (input q r true) u (common (q && r))) :
    firstChange q r t (common (q && r)) := by
  have b := (result q r).2.after (t-time)
  rw [←Carrier.add,←Carrier.add,Nat.add_sub_of_le l] at b
  refine ⟨b,?_⟩
  intro eq
  have h : Agree (common (q && r)) (ray (input q r false) t) (ray (input q r true) t) := by
    intro i hi
    by_cases k : i=↑(common (q && r))
    · rwa [k]
    exact b i (by omega)
  obtain ⟨u,v,g⟩ := a
  have d := h.after (u-t) _ (Int.le_refl _)
  rw [←Carrier.add,←Carrier.add,Nat.add_sub_of_le v] at d
  exact g d

theorem direct (u : Nat) (l : time≤u) : firstChange true true u 1577 := by
  apply persist true true u l
  refine ⟨time+6+12*u,by omega,?_⟩
  change ray _ _ 1577≠ray _ _ 1577
  rw [lowerRead ((result _ _).1 _) rfl,lowerRead ((result _ _).1 _) rfl]
  decide

theorem data (q r : Bool) (d : q≠r) (u : Nat) (l : time≤u) :
    firstChange q r u 22501 := by
  have e : (q && r)=false := by cases q <;> cases r <;> first | rfl | contradiction
  have k : upper (q && r) false=common (q && r) ∧
      upper (q && r) true=common (q && r) := by rw [e];decide
  have h : firstChange q r u (common (q && r)) := by
    apply persist q r u l
    refine ⟨time+24*u,by omega,?_⟩
    rw [←k.1,truth, k.1,←k.2,truth]
    exact d
  rw [e] at h
  exact h

theorem clearData (u : Nat) (l : time≤u) :
    Agree 22501 (ray (input false false false) u) (ray (input false false true) u) := by
  have g : Agree 22501 (ray (input false false false) time)
      (ray (input false false true) time) := by
    intro i h
    by_cases e : i=22501
    · rw [e]
      exact ((result false false).1 false).stored.trans ((result false false).1 true).stored.symm
    have b : Agree 22500 (ray (input false false false) time)
        (ray (input false false true) time) := (result false false).2
    exact b i (by omega)
  have f := g.after (u-time)
  rwa [←Carrier.add,←Carrier.add,Nat.add_sub_of_le l] at f

end Rule30.CounterBranch.Relay
