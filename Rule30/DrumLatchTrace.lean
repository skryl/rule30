import Rule30.DrumLatchFlip

/-! Two operations on the same physical phase bit. A wait preserves
it for five blocks. A delivery takes eight blocks and complements it
for the next operation. Every unlisted pin stays low. -/
namespace Rule30.DrumLatch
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

def waitTail := cmd 1++(cmd 2++(cmd 3++cmd 4))
def sendTail := cmd 1++(cmd 2++(cmd 5++(cmd 6++(cmd 2++(cmd 3++cmd 4)))))
def wait := cmd 0++waitTail
def send := cmd 0++sendTail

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
  ∀ ⦃x : Row⦄ ⦃ys : List Nat⦄, Held x (cs++ys) 11 a →
    Trace x pins ∧ Held (advance x pins.length) ys 11 d

theorem single (g : Fin 7) (b : Bool) : Path (cmd g) [pin g b] (source g b) (dest g b) := by
  intro x ys h
  have z := step h
  exact ⟨⟨z.1,trivial⟩,z.2⟩

theorem prepend (g : Fin 7) (b : Bool) {cs : List Nat} {pins : List Bool} {d : Nat}
    (v : Path cs pins (dest g b) d) :
    Path (cmd g++cs) (pin g b::pins) (source g b) d := by
  intro x ys h
  rw [List.append_assoc] at h
  have f := step (g:=g) (b:=b) h
  have t := v f.2
  exact ⟨⟨f.1,t.1⟩,t.2⟩

theorem waitEnd (b : Bool) :
    Path waitTail [false,false,false,false] (source 1 b) (source 0 b) :=
  prepend 1 b (prepend 2 b (prepend 3 b (single 4 b)))

theorem sendEnd (b : Bool) :
    Path sendTail [false,false,false,b,false,false,false] (source 1 b) (source 0 (!b)) := by
  have a := prepend 2 (!b) (prepend 3 (!b) (single 4 (!b)))
  rw [show source 2 (!b)=dest 6 b by cases b <;> rfl] at a
  have t := prepend 1 b (prepend 2 b (prepend 5 b (prepend 6 b a)))
  rw [show pin 6 b=b by cases b <;> rfl] at t
  exact t

theorem waitBlock (b : Bool) :
    Path wait (List.replicate 5 false) (source 0 b) (source 0 b) :=
  prepend 0 b (waitEnd b)

theorem sendBlock (b : Bool) :
    Path send [false,false,false,false,b,false,false,false] (source 0 b) (source 0 (!b)) :=
  prepend 0 b (sendEnd b)

end Rule30.DrumLatch
