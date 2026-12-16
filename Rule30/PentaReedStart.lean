import Rule30.PentaReedWrite

/-! The first visits find the last input position. Every later
position can be recovered from the elapsed clock alone. -/
namespace Rule30.Penta.Reed
open Rotor.Front.Pair.Compass.Queue (Panel)
open Veil
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

variable (p : CTS.Program) (q : Panel) (w : Word)
local notation "X" => Boot.board q w

theorem seek_cell (i : Nat) (h : i<w.length) :
    cell p q X (Boot.seek i)=Boot.last w.length i := by
  rw [cell,address,if_pos (Boot.quiet i)]
  exact Boot.answer _ _ _ h

theorem seek (i : Nat) (h : i<w.length) :
    walk p q X i=Boot.seek i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [walk,ih (by omega)]
    change step p (Boot.seek i) (cell p q X (Boot.seek i))=_
    rw [seek_cell p q w i (by omega),step,if_pos (Boot.quiet i),Boot.last,
      decide_eq_false (by omega),if_neg (by decide),Boot.carry]

theorem before (i : Nat) (h : i<w.length) : empty (walk p q X i)=false := by
  rw [seek p q w i h,empty,decide_eq_false (by simp [Boot.quiet])]

theorem enter (h : w≠[]) :
    walk p q X w.length=pack p (start w.length) 0 := by
  obtain ⟨i,g⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (List.length_pos_iff.mpr h))
  rw [g,walk,seek p q w i (by omega)]
  change step p (Boot.seek i) (cell p q X (Boot.seek i))=_
  rw [seek_cell p q w i (by omega),step,if_pos (Boot.quiet i),Boot.last,
    decide_eq_true (by omega),if_pos rfl,Boot.offset]

theorem start_order (i : Nat) (h : i<w.length) :
    walk p q X i<walk p q X (i+1) := by
  rw [walk,seek p q w i h]
  change _<step p (Boot.seek i) (cell p q X (Boot.seek i))
  rw [step,if_pos (Boot.quiet i)]
  split
  · rw [pack,join,residue,if_pos rfl,shifted]
    exact Nat.lt_of_lt_of_le (by omega : Boot.seek i<Boot.seek i+2)
      (Nat.le_trans (Nat.le_add_right ..) (Nat.le_add_right ..))
  omega

theorem hold (x : Row) (i j : Nat) (l : i≤j) (h : empty (walk p q x i)=true) :
    walk p q x j=walk p q x i := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le l
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [←Nat.add_assoc,walk,ih (by omega)]
    exact stable p _ _ h

end Rule30.Penta.Reed
