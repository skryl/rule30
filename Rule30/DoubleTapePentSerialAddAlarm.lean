import Rule30.DoubleTapePentSerialAddCompare
import Rule30.DoubleTapePentSerialAddEdit
import Rule30.DoubleTapeRemoteCode
import Rule30.DoubleTapePentRewriteStream

/-!
A finite perturbation with fixed exteriors and a fixed 64-cell alarm.
The first hit tests the carry out of the second addition, hence also
the order of two independently supplied operands.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.SerialAdd.Layout
open Two.Feedback
open Five.Add (Column)
set_option Elab.async false

def seed (l : Layout) (w : Word) (q : Register) : Row := fun j =>
  if j< -2 then l.make w Five.Velocity.arm (j+2) else Pent.select (Pent.seed 4) (enter q) j

def start (l : Layout) (w : Word) (q : Register) := shift (l.seed w q) (-2)
def turns (l : Layout) (n : Nat) := Remote.index (l.period n)
def arrival (l : Layout) (n : Nat) := Remote.date (l.period n) (l.turns n)
def input (l : Layout) (w : Word) (q : Register) :=
  shift (l.start w q) (Remote.site (l.turns w.length))
def encoder (l : Layout) (w : List Bool → Word) (q : List Bool → Register) :=
  Remote.encode 46 (fun b => l.start (w b) (q b)) (fun b => l.period (w b).length)

variable {l : Layout} {w v : Word} {q : Register} {x : Row} {u : Column}

theorem loaded (l : Layout) (w : Word) (q : Register) :
    l.Installed w (l.seed w q) Five.Velocity.arm q := by
  refine ⟨?_,((Pent.seed_ready 4).select (enter q)).copy fun _ _ => if_neg (by omega)⟩
  intro i hi
  rw [shift,seed,if_pos (by omega),show i+ -2+2=i by omega]

theorem terminal_of_return {t : Nat} {r : Register}
    (d : Down (run x t) Five.Velocity.arm) (a : Mode (run x t) (exit r)) :
    Remote.Terminal (shift x (-2)) t (Rewrite.active (exit r)) := by
  constructor
  · rw [Remote.translated];exact d
  · rw [Remote.translated];exact (Rewrite.signal a).1
  rw [Remote.translated];exact (Rewrite.signal a).2

theorem terminal (l : Layout) (w : Word) (q : Register) :
    Remote.Terminal (l.start w q) (l.period w.length) (Rewrite.active (exit (last w q))) :=
  terminal_of_return (l.loaded w q).send.1 (l.loaded w q).send.2

theorem first_hit (l : Layout) (w : Word) (q : Register) (t : Nat) :
    Remote.First (l.input w q) t ↔ t=l.arrival w.length ∧ right (last w q)=true := by
  rw [input,turns,(l.terminal w q).first (Nat.le_refl _)]
  simp [Rewrite.active,arrival,turns,(exits _).1]

theorem detect (l : Layout) (w : Word) (q : Register) :
    Remote.alarm.eventually (l.input w q) ↔ right (last w q)=true := by
  rw [input,turns,(l.terminal w q).eventually (Nat.le_refl _)]
  simp [Rewrite.active,(exits _).1]

theorem encoded (l : Layout) (w : List Bool → Word) (q : List Bool → Register) (b : List Bool) :
    (l.encoder w q).row b=l.input (w b) (q b) := by
  apply Remote.physical b (l.terminal (w b) (q b))
  intro j hi
  rw [start,shift,seed,if_neg (by omega),Pent.blank _ _ (by omega)]

theorem compare (l : Layout) (n x y t : Nat) (hx : x+1<2^n) (hy : y<2^n) :
    Remote.First (l.input (columns n x y) 1) t ↔ t=l.arrival n ∧ y≤x := by
  rw [first_hit,SerialAdd.size,(SerialAdd.compare n x y hx hy).2.1]

theorem order (l : Layout) (x y : Nat) :
    Remote.alarm.eventually (l.input (columns (bits x y) x y) 1) ↔ y≤x := by
  rw [detect,(SerialAdd.compare _ x y (fits x y).1 (fits x y).2).2.1]

theorem output (l : Layout) (x y : List Bool → Nat) (b : List Bool) (t : Nat) :
    let ops := fun w => columns (bits (x w) (y w)) (x w) (y w)
    Remote.First ((l.encoder ops (fun _ => 1)).row b) t ↔
      t=l.arrival (bits (x b) (y b)) ∧ y b≤x b := by
  dsimp only
  rw [encoded]
  exact l.compare _ _ _ _ (fits _ _).1 (fits _ _).2

def position (l : Layout) (n i : Nat) (b : Bool) := l.site i b+2-Remote.site (l.turns n)
def altered (l : Layout) (w : Word) (q : Register) (i : Nat) (b : Bool) :=
  shift (shift (l.edit (l.seed w q) i b) (-2)) (Remote.site (l.turns w.length))

theorem single_edit (l : Layout) (w : Word) (q : Register) (i : Nat) (b : Bool) (j : Int) :
    l.altered w q i b j≠run (l.input w q) (l.date i b) j ↔ j=l.position w.length i b := by
  rw [input,start,Remote.translated,Remote.translated,shift,shift,altered,shift,shift,single,position]
  omega

theorem written (l : Layout) (v : Word) (u : Column) (w : Word) (q : Register) (b : Bool) :
    let z := v++u::w
    run (l.input z q) (l.date v.length b) (l.position z.length v.length b)=
      if b then total u (last v q) else half u (last v q) := by
  dsimp only
  rw [input,start,Remote.translated,Remote.translated,shift,shift,position]
  rw [show l.site v.length b+2-Remote.site (l.turns (v++u::w).length)+
      Remote.site (l.turns (v++u::w).length)+ -2=l.site v.length b by omega]
  exact (l.loaded (v++u::w) q).pin b

theorem influence (l : Layout) (v : Word) (u : Column) (w : Word) (q : Register) (b : Bool) :
    let z := v++u::w
    let j := l.position z.length v.length true
    run (l.altered z q v.length b) (l.delay b) j=
      (!(run (l.input z q) (l.date v.length true) j)) := by
  dsimp only
  rw [input,start,altered,Remote.translated,Remote.translated,Remote.translated,Remote.translated,
    shift,shift,shift,shift,position]
  rw [show l.site v.length true+2-Remote.site (l.turns (v++u::w).length)+
      Remote.site (l.turns (v++u::w).length)+ -2=l.site v.length true by omega]
  exact (l.loaded (v++u::w) q).changed b

theorem edit_terminal (l : Layout) (v : Word) (u : Column) (w : Word) (q : Register) (b : Bool) :
    let z := v++u::w
    let t := l.period z.length-l.date v.length b
    l.date v.length b+t=l.period z.length ∧
    Remote.index t≤l.turns z.length ∧
    Remote.Terminal (shift (l.edit (l.seed z q) v.length b) (-2)) t
      (Rewrite.active (exit (last (v++flip b u::w) q))) := by
  have e := (l.loaded (v++u::w) q).returned b
  have a : l.date v.length b+(l.period (v++u::w).length-l.date v.length b)=
      l.period (v++u::w).length := by
    rw [List.length_append,List.length_cons]
    exact (l.room v.length w.length b).1
  refine ⟨a,?_,terminal_of_return e.1 e.2⟩
  dsimp only [turns,Remote.index]
  omega

theorem edited_first (l : Layout) (v : Word) (u : Column) (w : Word) (q : Register)
    (b : Bool) (t : Nat) :
    let z := v++u::w
    Remote.First (l.altered z q v.length b) t ↔
      l.date v.length b+t=l.arrival z.length ∧ right (last (v++flip b u::w) q)=true := by
  obtain ⟨a,h,e⟩ := l.edit_terminal v u w q b
  dsimp only
  rw [altered,e.first h]
  have c : l.arrival (v++u::w).length=l.date v.length b+
      Remote.date (l.period (v++u::w).length-l.date v.length b) (l.turns (v++u::w).length) := by
    unfold arrival Remote.date
    omega
  rw [c,Nat.add_left_cancel_iff]
  simp [Rewrite.active,(exits _).1]

theorem edited_detect (l : Layout) (v : Word) (u : Column) (w : Word) (q : Register) (b : Bool) :
    Remote.alarm.eventually (l.altered (v++u::w) q v.length b) ↔
      right (last (v++flip b u::w) q)=true := by
  obtain ⟨_,h,e⟩ := l.edit_terminal v u w q b
  rw [altered,e.eventually h]
  simp [Rewrite.active,(exits _).1]

theorem before_quiet (l : Layout) (v : Word) (u : Column) (w : Word) (q : Register)
    (b : Bool) (t : Nat) (lt : t<l.date v.length b) :
    ¬Remote.alarm.fires (run (l.input (v++u::w) q) t) := by
  intro f
  have a := ((l.terminal (v++u::w) q).sound (Nat.le_refl _) f).1
  have := (l.edit_terminal v u w q b).1
  unfold Remote.date at a
  omega

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.SerialAdd.Layout
