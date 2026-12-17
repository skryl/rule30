import Rule30.TrackFugueFlow
import Rule30.TrackFugueAlarm

/-! The one-letter positive control uses the same encoding as
every live tape. At tick 954 both meaningful X rails and all six
padding bits are blank. The alarm includes both of those rails. -/
namespace Rule30.TrackFugue
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Packet (Has)
set_option Elab.async false
set_option maxRecDepth 3000

def input (z : Word) := Weave.start table (true,z)
def trial := install.row [true]

theorem exhausted :
    CTS.halted (iterateSource CTS.next (input [true]) 36) ∧
    ∀j<36,¬CTS.halted (iterateSource CTS.next (input [true]) j) := by
  refine ⟨rfl,?_⟩
  have h : ∀ j : Fin 36,(iterateSource CTS.next (input [true]) j.val).tape≠[] := by decide +kernel
  exact fun j l => h ⟨j,l⟩

private theorem at_test (t : Nat) :
    Has (run trial t) (↑t) 460 (both (some true) none t) := by
  change Has (run (code.row [true]) t) _ _ _
  rw [placed]
  simpa only [origin,Int.mul_zero,Int.zero_add] using together (field [true]) t 0

private theorem test_read (t : Nat) (js : List Nat) (l : js.all (fun i => decide (i<460))=true) :
    pick (run trial t) (↑t) js=clone (both (some true) none t) js := by
  exact List.map_congr_left fun i g => (at_test t i (of_decide_eq_true (List.all_eq_true.mp l i g))).symm

theorem terminal :
    pick trial 0 (Xsites 0)=Weave.letter true ∧
    pick (run trial 145) 145 (Ysites 0)=Y true ∧
    pick (run trial 954) 954 (Xsites 0)=blank := by
  refine ⟨(test_read 0 (Xsites 0) (by decide)).trans ?_,
    (test_read 145 (Ysites 0) (by decide)).trans ?_,
    (test_read 954 (Xsites 0) (by decide)).trans ?_⟩ <;> decide +kernel

theorem tapes :
    let c := input [true]
    (keep (pick trial 0 (Xsites 0)),trim (pick (run trial 145) 145 (Ysites 0)),
      keep (pick (run trial 954) 954 (Xsites 0)))=
    ((Code.epoch c 0).tape,(Code.epoch c 1).tape,(Code.epoch c 2).tape) := by
  rw [terminal.1,terminal.2.1,terminal.2.2]
  decide +kernel

theorem dependence :
    trial 159=true ∧ run trial 145 304=true ∧
    run (alter trial 159) 145 304=false ∧
    ¬alarm.fires (run (alter (run trial 145) 304) 809) ∧
    ¬alarm.fires (run (alter trial 159) 954) := by
  have h : trial 159=true := (at_test 0 159 (by decide)).symm.trans (by decide +kernel)
  have g : run trial 145 304=true := (at_test 145 159 (by decide)).symm.trans (by decide +kernel)
  have r : run (alter trial 159) 145 304≠true := fun e => (east_of trial 159 145).1 (e.trans g.symm)
  exact ⟨h,g,by cases e : run (alter trial 159) 145 304 <;> simp_all,
    (interrupt 145 (by decide)).1,(interrupt 0 (by decide)).1⟩

theorem shared (v : Word) (j : Int) (l : j<230) :
    trial j=install.row (letters (true::v)) j := by
  rw [ready,show trial=code.row [true] from rfl,placed,placed,plane,plane]
  have h : field [true] (j/230)=field (arrange (true::v)) (j/230) := by
    by_cases g : j<0
    · rw [field,field,if_pos (by omega),if_pos (by omega)]
    rw [show j/230=0 by omega];rfl
  rw [h]

end Rule30.TrackFugue
