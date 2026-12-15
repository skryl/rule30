import Rule30.CyclicBankPort

/-! A stored letter reaches an actual later logic input and affects
the next tick. The validity and occupancy bits survive the intervention. -/
namespace Rule30.CyclicBank
open Plan.Packed
set_option Elab.async false

/-- Consequence of a data read in the Rule 30 material itself. -/
theorem consume (s : Bank) (i : Nat) :
    run (row s) (272*i+10) 245=((s i).present && !(s i).high) := by
  obtain ⟨a,b,c⟩ := stored.port s i
  change localRule (run (row s) (272*i+9) 244)
    (run (row s) (272*i+9) (244+1)) (run (row s) (272*i+9) (244+2))=_
  rw [a,b,c]
  cases (s i).present <;> cases (s i).high <;> rfl

/-- Change just one already written payload cell. At the corresponding
read that same letter changes, leaving the occupancy and clock intact.
All positions strictly to its right are unaltered. -/
theorem edge (s : Bank) (i : Nat) (k : Fin 2) :
    let z := run (row s) 9
    let a := 244+(k.val:Int)
    let y := edit z (a-272*(i:Int))
    Rightmost (run y (272*i)) (run (row s) (272*i+9)) a := by
  let z := run (row s) 9
  let a := 244+(k.val:Int)
  let j := a-272*(i:Int)
  have d : Rightmost (edit z j) z j :=
    ⟨by simp [edit],fun l h => by rw [edit,if_neg (by omega)]⟩
  have r := d.after (272*i)
  rw [show j+↑(272*i:Nat)=a by unfold j;omega] at r
  unfold z at r
  rw [←run_add,show 9+272*i=272*i+9 by omega] at r
  exact r

theorem intervene (s : Bank) (i : Nat) :
    let y := edit (run (row s) 9) (244-272*(i:Int))
    let z := run y (272*i)
    clock z=true ∧ z 246=(s i).present ∧
    receive z=(if (s i).present then [!(s i).high,(s i).high] else []) ∧
    run y (272*i+1) 245=(!((s i).present && !(s i).high)) := by
  let y := edit (run (row s) 9) (244-272*(i:Int))
  let z := run y (272*i)
  have r : Rightmost z (run (row s) (272*i+9)) 244 := edge s i 0
  obtain ⟨a,b,c⟩ := stored.port s i
  have k : clock z=true := by
    have v := clock.exact s (272*i+9)
    rw [decide_eq_true (by omega),clock] at v
    rw [clock,r.2 267 (by decide),r.2 271 (by decide),r.2 279 (by decide),
      r.2 296 (by decide),r.2 297 (by decide),v]
  have m : z 244=(!((s i).present && (s i).high)) := by
    rw [←a]; exact (show ∀ a b : Bool, a≠b → a=(!b) by decide) _ _ r.1
  have n := (r.2 (244+1) (by decide)).trans b
  have o := (r.2 (244+2) (by decide)).trans c
  refine ⟨k,o,?_,?_⟩
  · change receive z=_
    rw [receive,k,if_pos rfl,occupied,m,n,o]
    cases (s i).present <;> rfl
  change localRule (z 244) (z (244+1)) (z (244+2))=_
  rw [m,n,o]
  cases (s i).present <;> cases (s i).high <;> rfl

end Rule30.CyclicBank
