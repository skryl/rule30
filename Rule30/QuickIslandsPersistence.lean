import Rule30.QuickIslandsEdit
import Rule30.QuickIslandsSimulation

/-! A comparison changes only the live one-cell result. Every
remaining enabled test reverses. Idle and disabled tests stay
silent, even after an arbitrary number of later writes. -/
namespace Rule30.Quick.Islands

theorem opposite (o : Op) (v : Bool) : o.next (!v)=(!o.next v) := by
  obtain ⟨a,b⟩ := o
  cases a <;> cases b <;> cases v <;> rfl

theorem alternate (o : Op) (v : Bool) :
    o.report (!v)=true ↔ o.second=true ∧ o.report v=false := by
  obtain ⟨a,b⟩ := o
  cases a <;> cases b <;> cases v <;> decide

variable {P : Plan} {u : Row} {v : Bool} {k : Nat}

theorem carry {y : Row} (g : State (rail P k) (!(reg P v k)) y) (j : Nat) :
    State (rail P (k+j)) (!(reg P v (k+j))) (run y (240*j)) := by
  induction j with
  | zero => exact g
  | succ j ih =>
    rw [Nat.mul_succ,run_add,←Nat.add_assoc,reg,←opposite]
    exact (tick ih).1

def invert (P : Plan) (v : Bool) (k : Nat) (y : Row) :=
  ∀ j,(run y (240*j) 7=(!(reg P v (k+j)))) ∧
    ∀ t<240,watch.fires (run y (240*j+t)) ↔
      (P (k+j)).second=true ∧ (P (k+j)).report (reg P v (k+j))=false ∧ t=77

theorem reversed {y : Row} (g : State (rail P k) (!(reg P v k)) y) :
    invert P v k y := by
  intro j
  have a := carry g j
  refine ⟨a.read.1,?_⟩
  intro t l
  rw [run_add,(tick a).2.1 _ l,alternate,and_assoc]

theorem diagnostic (h : State (rail P 0) v u) (i : Nat) :
    invert P v i (flip (run u (240*i))) := by
  have a := at_slot h i
  have b := edited_tick a
  have c := b.1
  rw [opposite,←reg] at c
  have d := reversed c
  intro j
  cases j with
  | zero =>
    refine ⟨?_,?_⟩
    · change flip _ 7=_
      rw [flip,if_pos rfl,a.read.1,Nat.add_zero]
    intro t l
    rw [Nat.add_zero,Nat.mul_zero,Nat.zero_add,b.2.1 _ l,alternate,and_assoc]
  | succ j =>
    rw [Nat.mul_succ,Nat.add_comm (240*j),show i+(j+1)=i+1+j by omega]
    obtain ⟨e,g⟩ := d j
    rw [run_add]
    refine ⟨e,?_⟩
    intro t l
    rw [Nat.add_assoc,run_add]
    exact g _ l

theorem written (h : State (rail P 0) v u) (i : Nat) (q : (P i).second=false) :
    let z := flip (run u (240*i+60))
    Silent z 180 ∧ invert P v (i+1) (run z 180) := by
  rw [run_add]
  obtain ⟨a,b⟩ := edit_output (at_slot h i) q
  rw [←reg] at b
  exact ⟨a,reversed b⟩

namespace Tag

theorem Layout.reversal (d : Layout) (w : Tape) (i : Nat) :
    invert (d.plan w) false i (flip (run (d.install w) (240*i))) := by
  rw [d.same_row]
  exact diagnostic (placed _ _) i

theorem Layout.new_bit (d : Layout) (w : Tape) (i : Nat) (q : (d.plan w i).second=false) :
    let z := flip (run (d.install w) (240*i+60))
    Silent z 180 ∧ invert (d.plan w) false (i+1) (run z 180) := by
  rw [d.same_row]
  exact Islands.written (placed _ _) i q

end Tag
end Rule30.Quick.Islands
