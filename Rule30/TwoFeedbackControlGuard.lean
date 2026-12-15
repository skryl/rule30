import Rule30.TwoFeedbackControlProgram

/-!
The compiled trace and every subsequent suffix admit the same
fixed detector. One tested padding candidate keeps small instances
short. A conservative linear fallback always works.
-/
namespace Rule30.Two.Feedback.Control
open Recurrent Recurrent.Line Wall Routing.Op

def tape (w : Word) (d : Nat) := load w (Line.clock d stripe)

private theorem pins (w : Word) (d : Nat) :
    Pins (tape w d) (19*(42*w.length)+19*d) (load w ground) := by
  induction w with
  | nil => rw [List.length_nil,Nat.mul_zero,Nat.zero_add];exact command_word _ _
  | cons q w ih =>
    rw [List.length_cons,show 19*(42*(w.length+1))+19*d=
        (cmd q).width+(19*41+(19*(42*w.length)+19*d)) by
        change _=19+_;omega]
    exact preserve (cmd_safe q) (Pad.preserve_clock ih 41)

private theorem tail (w : Word) : Tail (load w ground) (42*w.length) := by
  induction w with
  | nil => exact fun _ _ => rfl
  | cons q w ih =>
    rw [List.length_cons,show 42*(w.length+1)=42*w.length+41+1 by omega]
    exact op_tail (clock_tail ih 41) (cmd_safe q)

theorem fixed (w : Word) (d : Nat) : Pad.Fixed (tape w d) (42*w.length+d) := by
  induction w with
  | nil =>
    rw [List.length_nil,Nat.mul_zero,Nat.zero_add]
    exact Parity.clock_tail_stripe _
  | cons q w ih =>
    rw [List.length_cons,show 42*(w.length+1)+d=42*w.length+d+41+1 by omega]
    apply Pad.pull _ (Pad.pull_clock ih 41)
    intro i l
    have e := (Routing.Op.ready (cmd_safe q) (Line.clock 41 (tape w d))).2 i l
    change run _ 13 (i+13-19)=_ at e
    rw [show i+13-19=i-6 by omega] at e
    exact e

def check (d : Nat) : Word → Bool
  | [] => true
  | q::w => Guard.check (tape (q::w) d) (42*(q::w).length) d && check d w

def compact (n : Nat) := 15+56*n
def fallback (n : Nat) := 15+85720*n

def delay (w : Word) := if check (compact w.length) w then compact w.length else fallback w.length

structure Clear (w : Word) (d : Nat) : Prop where
  phase : d%8=7
  room : 294*w.length≤6*d
  valid : (6≤d ∧ 514290*w.length≤6*d) ∨ check d w=true

theorem clears (w : Word) : Clear w (delay w) := by
  unfold delay compact fallback
  split
  · exact ⟨by omega,by omega,Or.inr (by assumption)⟩
  exact ⟨by omega,by omega,Or.inl ⟨by omega,by omega⟩⟩

variable {u w : Word} {q : Letter} {d : Nat}

theorem Clear.next (a : Clear (q::w) d) : Clear w d := by
  have l := a.room
  rw [List.length_cons] at l
  refine ⟨a.phase,by omega,?_⟩
  rcases a.valid with ⟨u,h⟩|h
  · rw [List.length_cons] at h
    exact Or.inl ⟨u,by omega⟩
  rw [check,Bool.and_eq_true] at h
  exact Or.inr h.2

theorem Clear.suffix (a : Clear (u++w) d) : Clear w d := by
  induction u with
  | nil => exact a
  | cons q u ih => exact ih (Clear.next (q:=q) a)

theorem Clear.guarded (a : Clear w d) (h : 0<w.length) :
    Guard.Clear (tape w d) (42*w.length) d := by
  cases w with
  | nil => cases h
  | cons q w =>
    rcases a.valid with ⟨l,h⟩|h
    · exact Guard.far (pins _ _) (tail _) l (by omega)
    rw [check,Bool.and_eq_true] at h
    exact Guard.checked (by have := a.room;omega) h.1

end Rule30.Two.Feedback.Control
