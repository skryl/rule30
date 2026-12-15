import Rule30.CompassBellTrioPort

/-!
Continue to read the same column for a fourth tick. The word
1001 occurs on exactly the desired residue, but every installation
visits this residue. Phase selection and command selection are
different requirements.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Trio
open Ruler (frame)
open Pulse (Word)
open Plan (Target)
open HeadPilot (live)

def red : Bits := (true,false,false)

def fires (x : Row) := port x=red ∧ frame x 4 6=true

def seen (x : Row) (t : Nat) := line x t=red ∧ run x (t+4) (↑t+10)=true

theorem fourth (x : Row) (t : Nat) : fires (frame x t) ↔ seen x t := by
  rw [fires,physical,←Ruler.add,frame,seen,show 6+↑(t+4:Nat)=(↑t:Int)+10 by omega]

theorem cases13 (r : Fin 13) :
    (triple r.val=red ↔ r.val=2 ∨ r.val=3) ∧
    (triple r.val=red ∧ readAt r.val 4 6=true ↔ r.val=3) := by decide +revert +kernel

theorem phases (s : Nat) :
    (port (live s)=red ↔ s%13=2 ∨ s%13=3) ∧ (fires (live s) ↔ s%13=3) := by
  have u : frame (live s) 4 6=readAt (s%13) 4 6 := atSite s 4 6 (by decide)
  rw [fires,u,orbit]
  exact cases13 ⟨s%13,by omega⟩

theorem ready (p : Target) (z j : Nat) (w : Word) :
    fires (row p z j w) ↔ phase p j=p.mark ∧ w.head?=some true := by
  rw [row,(phases _).2,residue,armed]
  cases e : w.head? with
  | none => simp [label]
  | some b =>
    by_cases h : phase p j=p.mark <;> cases b <;> simp [label,h]

theorem strobe (p : Target) (z : Nat) (w : Word) (k : Nat) :
    seen ((code p z).row w) (32*k) ↔ (launch p z 0 w+k)%13=3 := by
  rw [←fourth,encoded,row,HeadPilot.advance]
  exact (phases _).2

theorem again (p : Target) (z : Nat) (w : Word) (n : Nat) :
    ∃ k, n≤k ∧ k<n+13 ∧ seen ((code p z).row w) (32*k) := by
  let k := n+(3+12*(launch p z 0 w+n))%13
  refine ⟨k,Nat.le_add_right ..,by unfold k; omega,?_⟩
  rw [strobe]
  unfold k
  omega

theorem falseAlarm :
    line ((code four 0).row []) 64=red ∧ ¬seen ((code four 0).row []) 64 ∧
    seen ((code four 0).row []) 96 ∧
      ¬Halts CTS.next four.marked (CTS.initial four.prog []) := by
  refine ⟨?_,?_,?_,unmarked four⟩
  · rw [←physical,encoded,row,show 64=32*2 from rfl,HeadPilot.advance]
    exact (phases _).1.mpr (by decide +kernel)
  · rw [show 64=32*2 from rfl,strobe]
    decide +kernel
  rw [show 96=32*3 from rfl,strobe]
  decide +kernel

end Rule30.Rotor.Front.Pair.Compass.Bell.Trio
