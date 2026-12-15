import Rule30.DoubleTapeRemoteBeatSix

/-! A six-reading observer for every finite train. An ordinary debit
and a one-cell change to the pending command share the same possible date. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Remote.Beat
open Ruler Routing.Op Two.Feedback.Control
set_option Elab.async false


open Pent.Rewrite (Pass active)
open Pent.Debit (Job)
open Two.Feedback
variable {x : Row} {T m t : Nat} {q : Bool}

theorem present (h : Terminal x T false) (large : index T≤m) :
    six (shift x (site m)) (date T m-31) :=
  (align _ _ _).mpr ((finish h large (by omega) (Nat.le_refl _)).mpr rfl)

theorem earlier (h : Terminal x T q) (large : index T≤m) (l : q=false → t<date T m-31) :
    ¬six (shift x (site m)) t := by
  rw [align]
  by_cases p : q=false → t<date T m-41
  · exact absent h large p
  have e : q=false := Classical.byContradiction (fun b => p (fun u => (b u).elim))
  subst q
  have r := l rfl
  rw [finish h large (Nat.le_of_not_lt fun g => p (fun _ => g)) (by omega)]
  omega

theorem short (h : Terminal x T q) (large : index T≤m) (t : Nat) :
    firstAt (six (shift x (site m))) t ↔ t=date T m-31 ∧ q=false := by
  constructor
  · rintro ⟨a,g⟩
    have e : q=false := Classical.byContradiction fun v => earlier h large (fun z => (v z).elim) a
    subst q
    have l := Nat.le_of_not_lt (fun z => earlier h large (t:=t) (fun _ => z) a)
    exact ⟨Nat.le_antisymm (Nat.le_of_not_lt (fun z => g _ z (present h large))) l,rfl⟩
  rintro ⟨rfl,rfl⟩
  exact ⟨present h large,fun _ l => earlier h large (fun _ => l)⟩

theorem path (ps : List Pass) (s : Pent.State) (t : Nat) :
    firstAt (six (input ps s)) t ↔ t=delay ps-31 ∧ Pent.Rewrite.Report.result ps s=0 := by
  rw [input,short (terminal ps s) (Nat.le_refl _)]
  simp [active,delay]

theorem debit (j : Job) (t : Nat) :
    firstAt (six (row j)) t ↔
      t=delay j.program-31 ∧ j.armed=true ∧ Pent.Debit.value j.y=0 := by
  rw [row,path,verdict]

theorem flip (j : Job) (t : Nat) :
    firstAt (six (edited j)) t ↔
      j.date+t=delay j.program-31 ∧ j.armed=false ∧ Pent.Debit.value j.y=0 := by
  rw [edited,short (alternate j) (room j)]
  have e : delay j.program-31=j.date+(date (Pent.Debit.Bank.rest j.head j.tail) (measured j)-31) := by
    unfold measured delay date
    rw [time]
    omega
  rw [e,Nat.add_left_cancel_iff,Bool.not_eq_false',Five.PairLatch.exact_borrow]
  simp [Pent.Debit.value]

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Remote.Beat
