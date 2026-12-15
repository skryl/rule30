import Rule30.QuickStopCode
import Rule30.CompassQueueFlareGroveInstall

/-! Every flag survives all the aligned copying generations.
The scan below continues through positive flags. Each positive
flag produces a distinct mark, and the remaining stem grows
forever after all the flags have gone. -/
namespace Rule30.Quick.Stop.Flags
open Rotor.Front.Pair.Compass.Queue.Flare
open Grove (target program flag rack side stem fuel input home atStep base stepAt)
open Focus.Path (state plus)


variable {d : Nat} {w : Tape}

def source (d : Nat) (w : Tape) := atStep (input d w)

private theorem consume (b : Bool) (v : Tape) :
    iterateSource CTS.next (side (flag b++v)) 6=side v := by
  cases b <;> simp [side,iterateSource,CTS.next,flag,program,Grove.expand,Grove.chunk,Grove.triple]
    <;> exact ⟨rfl,rfl⟩

private theorem within (b : Bool) (v : Tape) (j : Nat) (l : j<6) :
    target.marked (iterateSource CTS.next (side (flag b++v)) j) ↔ b=true ∧ j=2 := by
  have same : target.marked (iterateSource CTS.next (side (flag b++v)) j) =
      target.marked (iterateSource CTS.next (side (flag b)) j) := by
    have u : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 := by omega
    rcases u with rfl|rfl|rfl|rfl|rfl|rfl <;> cases b <;> rfl
  rw [same];unfold Rule30.Plan.Target.marked
  have u : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 := by omega
  rcases u with rfl|rfl|rfl|rfl|rfl|rfl <;> cases b <;> decide +kernel

theorem scan (d : Nat) (w : Tape) (j : Nat) :
    target.marked (iterateSource CTS.next (side (rack w++stem (fuel d))) j) ↔
      ∃ i,w[i]?=some true ∧ j=6*i+2 := by
  induction w generalizing j with
  | nil =>
    have a := (Grove.continueGrowing (fuel d-2) (j+1)).2 j (by omega)
    rw [show fuel d-2+2=fuel d by unfold fuel;omega] at a
    exact iff_of_false a.2 (by simp)
  | cons b w ih =>
    rw [rack,List.append_assoc]
    by_cases e : j<6
    · rw [within _ _ _ e]
      constructor
      · rintro ⟨rfl,rfl⟩
        exact ⟨0,rfl,rfl⟩
      rintro ⟨i,g,y⟩
      rw [show i=0 by omega] at g
      exact ⟨Option.some.inj g,by omega⟩
    rw [show j=6+(j-6) by omega,plus,consume,ih]
    constructor
    · rintro ⟨i,g,y⟩
      exact ⟨i+1,g,by omega⟩
    rintro ⟨i,g,y⟩
    cases i with
    | zero => omega
    | succ i => exact ⟨i,g,by omega⟩

theorem classified (h : w.length=2^d) (j : Nat) :
    target.marked (source d w j) ↔ ∃ i,w[i]?=some true ∧ j=stepAt (base d+i) := by
  have a := Grove.shift d h
  by_cases l : j<6*base d+3
  · exact iff_of_false (a.2 j l).2 (by rintro ⟨i,_,u⟩;unfold stepAt at u;omega)
  change target.marked (iterateSource CTS.next (home (input d w)) j) ↔ _
  rw [show j=6*base d+3+(j-(6*base d+3)) by omega,plus,a.1,scan]
  apply exists_congr
  intro i
  unfold stepAt
  exact and_congr_right (fun _ => by omega)

end Rule30.Quick.Stop.Flags
