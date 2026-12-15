import Rule30.TwoAffineStep

/-! Unsigned affine readout of two independent banks. Their periodic
updates may branch at zero and must preserve order. -/
namespace Rule30.Two.Affine
set_option Elab.async false

def pos (x : Nat) := decide (0<x)

variable {f g : Nat → Nat} {Q : Type}

theorem Regular.pos_eq (h : Regular f) (n : Nat) : pos (f n)=pos (f 0) := by
  simp only [pos,Nat.pos_iff_ne_zero,ne_eq,h.fixed n]

theorem Line.tail (h : Line f) (n : Nat) : pos (f (n+1))=pos (f 1) := by
  obtain ⟨s,e⟩ := h
  rw [e (n+1),e 1]
  simp [pos,Nat.pos_iff_ne_zero,Nat.add_eq_zero_iff,Nat.mul_eq_zero]

structure Form where
  base : Nat
  a : Nat
  b : Nat
  deriving Repr

def Form.read (r : Form) (x y : Nat) := r.base+r.a*x+r.b*y

theorem Form.line (r : Form) (x : Line f) (y : Line g) :
    Line (fun n => r.read (f n) (g n)) :=
  ((Line.constant r.base).plus (x.mul r.a)).plus (y.mul r.b)

theorem Form.regular (r : Form) (x : Regular f) (y : Regular g) :
    Regular (fun n => r.read (f n) (g n)) :=
  ((Regular.constant r.base).plus (x.mul r.a)).plus (y.mul r.b)

structure Frame (Q : Type) where
  pc : Q
  x : Form
  y : Form
  deriving Repr

def Frame.atBank (r : Frame Q) (x y : Nat) : Config Q := ⟨r.pc,r.x.read x y,r.y.read x y⟩

theorem Frame.family (r : Frame Q) (x : Line f) (y : Line g) :
    Family (fun n => r.atBank (f n) (g n)) :=
  Family.make r.pc (r.x.line x y) (r.y.line x y)

theorem Frame.step (r : Frame Q) (p : Q → Instr Q) (x : Regular f) (y : Regular g) :
    Family (fun n => Two.step p (r.atBank (f n) (g n))) :=
  advance p (fun _ => rfl) (r.x.regular x y) (r.y.regular x y)

structure Update where
  base : Nat
  jump : Nat
  rate : Nat
  deriving Repr

def Update.run (u : Update) : Nat → Nat
  | 0 => u.base
  | n+1 => u.base+u.jump+u.rate*n

theorem Update.positive (u : Update) : Line (fun n => u.run (n+1)) :=
  ⟨u.rate,fun n => by simp [Update.run]⟩

theorem Update.mono (u : Update) (a b : Nat) (h : a≤b) : u.run a≤u.run b := by
  cases a with
  | zero => cases b <;> simp [run] <;> omega
  | succ a =>
    cases b with
    | zero => omega
    | succ b =>
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega : a≤b)) _

end Rule30.Two.Affine
