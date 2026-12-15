import Rule30.DoubleTapeThreeStable
import Rule30.TwoMachine

/-! One repeating access schedule, two mutable labels per phase
and one halt value. Register updates and high or zero traces are
computed independently. No control state is used to load the maps. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Schedule
open Rule30.Two
set_option Elab.async false

inductive Op where
  | incX | incY | decX | decY
  deriving DecidableEq, Repr

def Op.x : Op → Nat → Nat
  | .incX => Nat.succ
  | .decX => Nat.pred
  | _ => id

def Op.y : Op → Nat → Nat
  | .incY => Nat.succ
  | .decY => Nat.pred
  | _ => id

def Op.answer (x y : Nat) : Op → Bool
  | .decX => decide (0<x)
  | .decY => decide (0<y)
  | _ => true

structure Line where
  op : Op
  route : Bool → State → State

def Line.choose (l : Line) (b : Bool) (q : State) := if q=2 then 2 else l.route b q

abbrev PC (d : Nat) := Fin (d+1) × State
abbrev Table (d : Nat) := Fin (d+1) → Line
variable {d : Nat}

def loc (d i : Nat) : Fin (d+1) := ⟨i%(d+1),Nat.mod_lt i (by omega)⟩
def turn (r : Fin (d+1)) (q : State) : PC d := (loc d (r.val+1),q)

def machine (p : Table d) (u : PC d) : Instr (PC d) :=
  let l := p u.1
  let a := turn u.1 (l.choose true u.2)
  let b := turn u.1 (l.choose false u.2)
  if u.2=2 then .halt else
    match l.op with
    | .incX => .incX a
    | .incY => .incY a
    | .decX => .decX a b
    | .decY => .decY a b

def line (p : Table d) (i : Nat) := p (loc d i)
def X (p : Table d) := walk (fun i => (line p i).op.x)
def Y (p : Table d) := walk (fun i => (line p i).op.y)
def bitAt (p : Table d) (x y i : Nat) := (line p i).op.answer (X p x i) (Y p y i)
def maps (p : Table d) (x y : Nat) : Program :=
  fun i => (line p i).choose (bitAt p x y i)

theorem loc.rep (d i : Nat) : loc d (i+(d+1))=loc d i := by
  apply Fin.ext
  simp [loc]

theorem line.rep (p : Table d) (i : Nat) : line p (i+(d+1))=line p i := by
  rw [line,loc.rep];rfl

theorem X.ordered (p : Table d) (x : Nat) : Ordered (X p x) (d+1) := by
  apply walk.ordered
  · intro i;rw [line.rep]
  intro i a b h
  cases (line p i).op <;> simp only [Op.x,id_eq,Nat.pred_eq_sub_one] <;> omega

theorem Y.ordered (p : Table d) (y : Nat) : Ordered (Y p y) (d+1) := by
  apply walk.ordered
  · intro i;rw [line.rep]
  intro i a b h
  cases (line p i).op <;> simp only [Op.y,id_eq,Nat.pred_eq_sub_one] <;> omega

def lead (d x y : Nat) := (max x y+1)*(d+1)

theorem stable (p : Table d) (x y i : Nat) (le : lead d x y≤i) :
    maps p x y (i+(d+1))=maps p x y i := by
  have a := (X.ordered p x).bounded (max x y) (s:=0) (Nat.le_max_left x y)
    (i:=i) (by rw [Nat.zero_add];exact le)
  have b := (Y.ordered p y).bounded (max x y) (s:=0) (Nat.le_max_right x y)
    (i:=i) (by rw [Nat.zero_add];exact le)
  rw [maps,maps,bitAt,bitAt,line.rep]
  congr 1
  cases (line p i).op <;> simp only [Op.answer,Nat.pos_iff_ne_zero,ne_eq,a,b]

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Schedule
