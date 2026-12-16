import Rule30.MovingReelContrast

/-! The generated answer is a literal held at the same site on
every storage turn. Each Rule 110 evaluation there recopies it. -/
namespace Rule30.MovingReel
open Routing.Op (LeftEq)

def contactTime (k : Nat) := 103081+period*k
def contactRow (a : Bool) (n k : Nat) := run (station (exampleSeed a n)) (period*k)
def storedState (a : Bool) (n k : Nat) :=
  (initial a true true false true).history (delay n) 0 k
def remainder (n k : Nat) := assemble (delay n) k (cutoff n-k)

theorem contactRow.actual (a : Bool) (n k : Nat) (i : Int) :
    contactRow a n k i=run (exampleSeed a n) (contactTime k) (i-47572) := by
  unfold contactRow station
  rw [Recurrent.translate,←run_add,contactTime]

theorem storedState.next (a : Bool) (n k : Nat) :
    storedState a n (k+1)=(storedState a n k).advance (delay n k) := by
  rw [storedState,Register.history,Nat.zero_add]
  rfl

theorem remainder.step (n k : Nat) (l : k<cutoff n) :
    remainder n k=plate (delay n k) (remainder n (k+1)) := by
  rw [remainder,show cutoff n-k=cutoff n-(k+1)+1 by omega,assemble]
  rfl

theorem contactRow.atTurn (a : Bool) (n k : Nat) (l : k≤cutoff n) :
    LeftEq (contactRow a n k) (remainder n k) ∧
    (storedState a n k).placed (contactRow a n k) := by
  induction k with
  | zero =>
    rw [contactRow,Nat.mul_zero,run,remainder,Nat.sub_zero,storedState,Register.history,exampleSeed]
    exact finiteSeed.start a true true false true n
  | succ k ih =>
    obtain ⟨q,w⟩ := ih (by omega)
    rw [remainder.step n k (by omega)] at q
    have h : Prepared (contactRow a n k) (remainder n (k+1)) (storedState a n k) (delay n k) :=
      ⟨q,w⟩
    rw [storedState.next,contactRow,Nat.mul_succ,run_add]
    exact h.returns

theorem contactRow.ready (a : Bool) (n k : Nat) (l : k<cutoff n) :
    Prepared (contactRow a n k) (remainder n (k+1)) (storedState a n k) (delay n k) := by
  obtain ⟨q,w⟩ := contactRow.atTurn a n k (by omega)
  rw [remainder.step n k l] at q
  exact ⟨q,w⟩

theorem storedState.value (a : Bool) (n k : Nat) (l : 0<k) (u : k≤release n) :
    storedState a n k=save a := by
  rw [storedState,snapshot.equal,snapshot,if_neg (by omega),if_pos u,
    show (initial a true true false true).answer=a by cases a <;> decide]

theorem storedState.silent (a : Bool) (n k : Nat) (l : k<release n) :
    ((storedState a n k).advance (delay n k)).a=false := by
  rw [←storedState.next,storedState]
  apply Bool.eq_false_iff.mpr
  exact fun h => Nat.not_le.mpr l ((snapshot.active _ _ _).mp h).1

theorem contactRow.storage (a : Bool) (n k : Nat) (l : 0<k) (u : k≤release n) :
    let x := exampleSeed a n
    run x (contactTime k) (-47572)=a ∧ run x (contactTime k) (-47571)=true ∧
    run x (contactTime k) (-47570)=true ∧ run x (contactTime k+14) (-47578)=a := by
  have h := contactRow.ready a n k (by unfold cutoff;omega)
  rw [storedState.value a n k l u] at h
  obtain ⟨f,g,r⟩ := Register.cells h.data
  rw [contactRow.actual] at f g r
  have w := h.result.1
  unfold contactRow station at w
  rw [←run_add,Recurrent.translate,←run_add,
    show 103081+(period*k+14)=contactTime k+14 by unfold contactTime;omega,
    show (save a).answer=a by cases a <;> decide] at w
  refine ⟨f.trans ?_,g,r.trans ?_,w⟩ <;> cases a <;> decide

end Rule30.MovingReel
