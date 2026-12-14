import Rule30.QuickTimedCode

/-!
The same stationary 17-cell detector recognizes each operation by
eventual firing. An input bit changes only its own positive site.
-/
namespace Rule30.Quick.Priority.Timed

def reports (n : Nat) (l : List Bool) := (answer true).eventually (program.row (job n l))

theorem functions (a b c : Bool) (l : List Bool) :
    let u := a::b::c::l
    (reports 13 u ↔ a=false) ∧ (reports 38 u ↔ (a && b)=true) ∧
      (reports 39 u ↔ nand a b=true) ∧ (reports 40 u ↔ (!a || b)=true) ∧
      (reports 52 u ↔ (a || b && c)=true) := by
  simp only [reports,output,encoded]
  exact (live (a::b::c::l)).bus

theorem nand_gate (a b : Bool) (l : List Bool) :
    reports 39 (a::b::l) ↔ nand a b=true := by
  rw [reports,output,encoded]
  exact (live (a::b::l)).bus.2.2.1

theorem changes (n : Nat) (l r : List Bool) (j : Nat)
    (h : ∀ i, i≠j → flags l i=flags r i) (i : Int) (hi : i≠50+42*↑j) :
    program.row (job n l) i=program.row (job n r) i := by
  rw [separate,separate,encoded,encoded]
  split
  · rfl
  apply changed _ _ (j+1)
  · intro k hk
    cases k with
    | zero => rfl
    | succ k =>
      simpa only [flags,List.getElem?_cons_succ] using h k (by omega)
  unfold site base
  omega

end Rule30.Quick.Priority.Timed
