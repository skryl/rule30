import Rule30.WatchHeadCanalCounterpointReceiver

/-! By tick 118, sixty of the sixty-four possible histories on
the long branch have committed to silence. For the other four,
check the remaining three bits of the actual assignment. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Counterpoint

def opening (h : Nat) : List Stage := (late (h <<< 3)).take 3
def limit (h : Nat) : Result :=
  let v := secondCase (h <<< 3)
  ⟨false,v.station,v.tail+432⟩

def continueWith (h : Nat) := h=11 ∨ h=39 ∨ h=50 ∨ h=51

instance (h : Nat) : Decidable (continueWith h) := by
  unfold continueWith
  infer_instance

set_option maxRecDepth 18000
set_option maxHeartbeats 120000000
set_option Elab.async false

theorem partialCheck : ∀i : Fin 64,¬continueWith i.val →
    verify (limit i.val) false (opening i.val) 0 (seed true false)=true ∧
    454≤cost (limit i.val) (opening i.val) ∧
    cost (limit i.val) (opening i.val)+41*(limit i.val).station+11≤4825 := by
  decide +kernel

private def caseOf (j : Nat) := if j<8 then 88+j else if j<16 then 304+j else 384+j

private theorem lastOnes : ∀j : Fin 32,
    verify (secondCase (caseOf j.val)) false (late (caseOf j.val)) 0 (seed true false)=true := by
  decide +kernel

theorem finalCheck (u : Nat) (l : continueWith (u >>> 3)) :
    verify (secondCase u) false (late u) 0 (seed true false)=true := by
  unfold continueWith at l
  rw [Nat.shiftRight_eq_div_pow,show 2^3=8 by decide] at l
  have a : ∃j : Fin 32,caseOf j.val=u := by
    rcases l with t|t|t|t
    · exact ⟨⟨u-88,by omega⟩,by dsimp [caseOf];split <;> omega⟩
    · exact ⟨⟨u-304,by omega⟩,by dsimp [caseOf];split <;> first | omega | split <;> omega⟩
    · exact ⟨⟨u-384,by omega⟩,by dsimp [caseOf];split <;> first | omega | split <;> omega⟩
    exact ⟨⟨u-384,by omega⟩,by dsimp [caseOf];split <;> first | omega | split <;> omega⟩
  obtain ⟨j,rfl⟩ := a
  exact lastOnes j

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Counterpoint
