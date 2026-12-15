import Rule30.DoubleTapeThreeScheduleBound

/-! Relate the trit at each instruction to the actual program
counter. Advance the source only up to its first halt. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Schedule
open Rule30.Two
set_option Elab.async false

variable {d i j x y : Nat} {p : Table d} {q : State}

def cfg (p : Table d) (x y : Nat) (q : State) (i : Nat) : Config (PC d) :=
  ⟨(loc d i,path p x y q i),X p x i,Y p y i⟩

theorem done :
    stopped (machine p) (cfg p x y q i) ↔ path p x y q i=2 := by
  simp only [stopped,machine,cfg]
  split
  · simp_all
  cases (p (loc d i)).op <;> simp_all

theorem loc.next (d i : Nat) : loc d ((loc d i).val+1)=loc d (i+1) := by
  apply Fin.ext
  simp only [loc,Nat.mod_add_mod]

theorem advance (h : path p x y q i≠2) :
    Two.step (machine p) (cfg p x y q i)=cfg p x y q (i+1) := by
  have a : path p x y q (i+1)=(line p i).choose (bitAt p x y i) (path p x y q i) := rfl
  have b : X p x (i+1)=(line p i).op.x (X p x i) := rfl
  have c : Y p y (i+1)=(line p i).op.y (Y p y i) := rfl
  simp only [cfg,Two.step,machine,if_neg h,turn,a,b,c,loc.next,bitAt,line]
  cases (p (loc d i)).op with
  | incX | incY => rfl
  | decX =>
    by_cases u : X p x i=0
    · simp [u,Op.answer,Op.x,Op.y]
    simp [u,Op.answer,Op.x,Op.y,Nat.pos_of_ne_zero u,Nat.pred_eq_sub_one]
  | decY =>
    by_cases v : Y p y i=0
    · simp [v,Op.answer,Op.x,Op.y]
    simp [v,Op.answer,Op.x,Op.y,Nat.pos_of_ne_zero v,Nat.pred_eq_sub_one]

def installed (p : Table d) (x y : Nat) (q : State) :=
  Finish.row (maps p x y) q (limit d x y)

theorem trace (p : Table d) (x y : Nat) (q : State) (t : Nat) :
    (bell 2).fires (run (installed p x y q) t) ↔
      ∃ j, j≤limit d x y ∧ t=3232*j ∧ path p x y q j=2 :=
  Finish.exact_time _ _ _ _ _

theorem current (p : Table d) (x y : Nat) (q : State) (le : i≤limit d x y) :
    read (run (installed p x y q) (3232*i))=(cfg p x y q i).pc.2 := by
  have a := Finish.ready (maps p x y) q (limit d x y)
  exact (Finish.sample a.1 a.2 le).readout

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Schedule
