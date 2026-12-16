import Rule30.ForwardLoomBraidScanRow

/-! A physical feedback test. Feed writes the 110 answer and keeps C.
A following scan actually uses those two stored bits. Count supplies
an independent test in which both old bits survive every four steps. -/
namespace Rule30.ForwardLoom.Braid.Scan
open Routing.Op (LeftEq)

theorem reread {x y : Row} {s r a b c : Bool}
    (l : LeftEq x (instruction .feed s (instruction .scan r y))) (h : Holds x a b c) :
    run x 15 (-3)=rule110 a b c ∧ run x 15 (-6)=c ∧
      run x 26 (-10)=rule110 (rule110 a b c) c s := by
  obtain ⟨j,u,v⟩ := fed l h
  obtain ⟨f,g⟩ := regenerate l h
  have z := output f g
  rw [next,view_run,view,←run_add] at z
  exact ⟨j,u,z⟩

def counting : Plan := ⟨fun _ => .count,fun _ => false⟩

theorem countStep (a b : Bool) (k : Nat) :
    let d := counting.core a b false k
    counting.core a b false (k+1)=(d.1 ^^ d.2,!d.2) := by
  have e : counting.pin false k=false := by cases k <;> rfl
  rw [Plan.core,e]
  rfl

theorem countFour (a b : Bool) (k : Nat) :
    counting.core a b false (4*k)=(a,b) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 4*(k+1)=4*k+1+1+1+1 by omega]
    simp only [countStep,ih]
    cases a <;> cases b <;> rfl

theorem both (a b : Bool) (e : Row) (k : Nat) :
    let x := counting.seed a b false e
    run x (60*k) (-36*↑k+6)=a ∧ run x (60*k) (-36*↑k+3)=b := by
  have h := counting.observe a b false e (4*k)
  dsimp only at h
  rw [countFour,site,show 15*(4*k)=60*k by omega,show (-9:Int)*↑(4*k:Nat)= -36*↑k by omega] at h
  exact ⟨h.1,h.2.1⟩

theorem countPeriodic : Periodic counting 0 1 :=
  ⟨by decide,fun _ _ => ⟨rfl,rfl⟩⟩

end Rule30.ForwardLoom.Braid.Scan
