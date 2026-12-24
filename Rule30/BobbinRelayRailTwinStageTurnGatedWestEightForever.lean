import Rule30.BobbinRelayRailTwinStageTurnGatedWestEightDescent

/-!
Uniform bounds on both feedback-sensitive and unconditional-high evaluations.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight
open Plan.Packed
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

variable {x : Row} {o : Int}

theorem reaches {test : Nat → Bool} {r : Nat → Nat}
    (down : ∀k,test k=false → r (k+1)<r k)
    (j n : Nat) (l : r j<n) : ∃i<n,test (j+i)=true := by
  induction n generalizing j with
  | zero => omega
  | succ n ih =>
    cases e : test j with
    | true => exact ⟨0,by omega,e⟩
    | false =>
      obtain ⟨i,a,b⟩ := ih (j+1) (by have := down _ e;omega)
      refine ⟨i+1,by omega,?_⟩
      rw [show j+(i+1)=j+1+i by omega]
      exact b

/-- In every six gate invocations there is one whose ordinary
output would differ for the opposite first bit, all five other
pins held fixed. No intervention is part of the orbit. -/
theorem sensitive (h : Wall x o) (j : Nat) :
    ∃k,j≤k ∧ k<j+6 ∧
      (inputs x o k).testBit 0=site x o k ∧
      site x o (k+1)≠gate (inputs x o k ^^^ 1) := by
  obtain ⟨i,a,b⟩ := reaches (test:=fun k => uses (inputs x o k))
    (r:=fun k => useRank (frame x o k)) (fun k => (descending h k).1)
    j 6 (frameRank x o j).1
  refine ⟨j+i,by omega,by omega,(feedback h _).2,?_⟩
  rw [(feedback h _).1]
  simpa only [uses,bne_iff_ne] using b

/-- In every twelve gate invocations there is one whose output
is high for either first bit, including the physical one. -/
theorem setHigh (h : Wall x o) (j : Nat) :
    ∃k,j≤k ∧ k<j+12 ∧ site x o (k+1)=true ∧ gate (inputs x o k ^^^ 1)=true := by
  obtain ⟨i,a,b⟩ := reaches (test:=fun k => sets (inputs x o k))
    (r:=fun k => setRank (frame x o k)) (fun k => (descending h k).2)
    j 12 (frameRank x o j).2
  refine ⟨j+i,by omega,by omega,?_⟩
  rw [(feedback h _).1]
  exact Bool.and_eq_true _ _ |>.mp b

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight
