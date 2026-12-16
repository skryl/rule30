import Rule30.CyclicScanHornRefeedPort

/-! From any such contact the ordinary orbit reaches every subsequent visit on the selected branch, including another fully editable contact. No reset or new control is needed. -/
namespace Rule30.CyclicScan.Horn.Refeed
open HiddenTile.Holly
open HiddenTile.Holly.Home.Nine
set_option Elab.async false

variable {x : Row} {p q j k : Nat} {a : Bool}

theorem bridge (l : 2≤j) (h : j<early p q) (a : Bool) :
    state (feed p q) 0 (initial a true) (4*j+1)=portPhase a := by
  rw [state,Nat.zero_add,programStep,stored l h,probe]
  cases a <;> decide +kernel

theorem Dock.future (g : Dock x p q j a) (l : 2≤j) (h : j<early p q) (r : j<k) :
    Aligned (run x (tick k-quarter j)) (feed p q) (4*k) (label p q a true k) := by
  obtain ⟨m,d⟩ := Nat.exists_eq_add_of_le (show 4*j+1≤4*k by omega)
  have v := Program.combine (feed p q) 0 (initial a true) (4*j+1) m
  rw [Nat.zero_add,bridge l h,←d,programStep] at v
  have u := g.aligned.after m
  rw [orbit,←v,←d,show period*m=tick k-quarter j by unfold quarter tick period;omega] at u
  exact u

theorem Dock.later (g : Dock x p q j a) (l : 2≤j) (r : j<k) (h : k<early p q) :
    Dock (run x (quarter k-quarter j)) p q k a := by
  have u := g.future l (by omega) r
  rw [stored (by omega) h] at u
  rw [show quarter k-quarter j=tick k-quarter j+period by unfold quarter tick period;omega,run_add]
  exact arrive u

theorem Dock.storedRead (g : Dock x p q j a) (l : 2≤j) (r : j<k) (h : k<early p q) :
    let z := run x (tick k-quarter j)
    z 5=a ∧ z 7=true ∧ hWord z=bits (H a) := by
  let z := run x (tick k-quarter j)
  have u := g.future l (by omega) r
  rw [stored (by omega) h] at u
  have t := u.ready
  rw [probe] at t
  have v := controls t
  have a0 : z (-6)=false := (v 13 (by decide)).symm
  have a1 : z (-5)=false := (v 14 (by decide)).symm
  have a2 : z (-4)=false := (v 15 (by decide)).symm
  have w : 8≤width (register a true) := by cases a <;> decide
  have e : z 5=(data (register a true)).testBit 5 := (u.word 5 (by omega)).symm
  have d : z 7=(data (register a true)).testBit 7 := (u.word 7 (by omega)).symm
  change z 5=a ∧ z 7=true ∧ hWord z=bits (H a)
  rw [hWord,a0,a1,a2,e,d]
  cases a <;> decide

end Rule30.CyclicScan.Horn.Refeed
