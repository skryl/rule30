import Rule30.DoubleTapeQuadBytes
import Rule30.DoubleTapeQuadReportCode

/-!
A finite patch between common period-101 and blank exteriors,
with one fixed detector for every size and either entry pin.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Quad.Arithmetic.Bytes
set_option Elab.async false

def code (f : Job.Test) (q : State) :=
  Report.encoder (fun w => (decode w).monitor f) (fun w => (decode w).n+1) (fun _ => q)

theorem physical (x y : Nat) (f : Job.Test) (q : State) :
    (code f q).row (source x y)=(pair x y).word f q := by
  rw [code,Report.physical,decoded]
  rfl

theorem pin (x y : Nat) (f : Job.Test) (j : Int) :
    (code f 0).row (source x y) j≠(code f 3).row (source x y) j ↔ j= -2 := by
  rw [physical,physical,Job.entry_pin]

theorem size (x y : Nat) (f : Job.Test) (q : State) :
    ((code f q).data (source x y)).length=
      Report.size (9170*(count x+count y)+16356) := by
  simp only [code,Report.encoder,Seal.encode,List.length_ofFn,decoded]
  rw [Report.erase,report_time,date,Nat.add_assoc]
  rfl

theorem exact_time (x y t : Nat) :
    Report.alarm.fires (run ((code Job.accept 3).row (source x y)) t) ↔
      t=9170*(count x+count y)+6660 ∧ min x 3≤y := by
  rw [physical,Job.exact,date]
  simp only [pair,amount]

theorem marked (x y t : Nat) :
    Report.alarm.fires (run ((code Job.shortOne 3).row (source x y)) t) ↔
      t=9170*(count x+count y)+6660 ∧ min x 3=y+1 := by
  rw [physical,Job.marked,date]
  simp only [pair,amount]

theorem all_edits (k : Nat) (lt : k<8) (r : Two.Feedback.Five.Triple.Stage) :
    let x := (code Job.shortOne 3).row (source 2 1)
    let c := (pair 2 1).channel Job.shortOne
    (∀ t, Report.alarm.fires (run x t) ↔ t=25000) ∧
    (∀ t, ¬Report.alarm.fires (c.challenge x 0 k r t)) := by
  let v := ((bank 2).bytes 0).bits
  have l : k<v.length := by rw [Byte.width];exact lt
  have e : v=v.take k++v[k]::v.drop (k+1) := by
    rw [←List.drop_eq_getElem_cons l,List.take_append_drop]
  have h := Job.suppress (u:=pair 2 1) (amount 2) (amount 1) (j:=0) (by unfold Bank.n;omega) e r
  rw [List.length_take,Nat.min_eq_left (Nat.le_of_lt l)] at h
  rw [physical]
  have d : (pair 2 1).date=25000 := by
    rw [date]
    have := Nat.log2_le_self 1
    have := Nat.log2_le_self 2
    unfold count Three.Tandem.Bytes.count
    omega
  rw [d] at h
  exact h.2

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Quad.Arithmetic.Bytes
