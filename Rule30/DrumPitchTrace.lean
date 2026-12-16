import Rule30.DrumPitchFlip

/-! Certified capture and storage on blocks with genuine Tern semantics. -/
namespace Rule30.DrumPitch
open DrumMirror.Rail (Held)
open Recurrent (frame frame_add frame_zero)
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 500000

def advance (x : Row) : Nat → Row
  | 0 => x
  | k+1 => advance (jump x) k

def Trace (x : Row) : List Bool → Prop
  | [] => True
  | b::bs => Block x b ∧ Trace (jump x) bs

def body := cmd 1++(cmd 2++cmd 3)
def beginCode := cmd 0++body
def waitTail := cmd 5++body
def wait := cmd 4++waitTail

variable {x : Row} {u v : List Bool} {ys : List Nat} {b : Bool}

theorem clock (x : Row) (k : Nat) : advance x k=frame x (3*k) := by
  induction k generalizing x with
  | zero => rw [Nat.mul_zero,frame_zero];rfl
  | succ k ih =>
    rw [Nat.mul_succ,Nat.add_comm (3*k),frame_add]
    exact ih (jump x)

theorem add (x : Row) (k m : Nat) : advance x (k+m)=advance (advance x k) m := by
  rw [clock,clock,clock,Nat.mul_add,frame_add]

theorem Trace.append (a : Trace x u) (d : Trace (advance x u.length) v) : Trace x (u++v) := by
  induction u generalizing x with
  | nil => exact d
  | cons b u ih =>
    rw [Trace] at a
    exact ⟨a.1,ih a.2 d⟩

theorem Trace.get (a : Trace x u) (i : Nat) (l : i<u.length) : Block (advance x i) u[i] := by
  induction u generalizing x i with
  | nil => simp at l
  | cons b u ih =>
    rw [Trace] at a
    cases i with
    | zero => exact a.1
    | succ i => exact ih a.2 i (by simpa using l)

def Path (cs : List Nat) (pins : List Bool) (a d : Nat) :=
  ∀ ⦃x : Row⦄ ⦃ys : List Nat⦄, Held x (cs++ys) 12 a →
    Trace x pins ∧ Held (advance x pins.length) ys 12 d

theorem single (g : Fin 8) (l : g.val<6) (b : Bool) : Path (cmd g) [pin g b] (source g b) (dest g b) := by
  intro x ys h
  have z := step l h
  exact ⟨⟨z.1,trivial⟩,z.2⟩

theorem prepend (g : Fin 8) (l : g.val<6) (b : Bool) {cs : List Nat} {pins : List Bool} {d : Nat}
    (v : Path cs pins (dest g b) d) :
    Path (cmd g++cs) (pin g b::pins) (source g b) d := by
  intro x ys h
  rw [List.append_assoc] at h
  have f := step (g:=g) (b:=b) l h
  have t := v f.2
  exact ⟨⟨f.1,t.1⟩,t.2⟩

theorem bodyPath (b : Bool) :
    Path body [false,false,false] (source 1 b) (source 4 b) :=
  prepend 1 (by decide) b (prepend 2 (by decide) b (single 3 (by decide) b))

theorem startPath (b : Bool) :
    Path beginCode [b,false,false,false] (source 0 b) (source 4 b) := by
  have u := prepend 0 (by decide) b (bodyPath b)
  rw [show pin 0 b=b by cases b <;> rfl] at u
  exact u

theorem waitEnd (b : Bool) :
    Path waitTail [false,false,false,false] (source 5 b) (source 4 b) :=
  prepend 5 (by decide) b (bodyPath b)

theorem waitBlock (b : Bool) :
    Path wait (List.replicate 5 false) (source 4 b) (source 4 b) :=
  prepend 4 (by decide) b (waitEnd b)

theorem Path.concat {a c d : Nat} {qs ps : List Nat} {u v : List Bool}
    (h : Path qs u a c) (g : Path ps v c d) : Path (qs++ps) (u++v) a d := by
  intro x ys z
  rw [List.append_assoc] at z
  obtain ⟨r,s⟩ := h z
  obtain ⟨w,t⟩ := g s
  rw [List.length_append,add]
  exact ⟨r.append w,t⟩

end Rule30.DrumPitch
