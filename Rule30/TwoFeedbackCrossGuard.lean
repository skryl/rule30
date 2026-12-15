import Rule30.TwoFeedbackCrossLibrary
import Rule30.TwoFeedbackBranchTrace

/-!
The dense return admits the same alternating background, the same
shielded unread suffix and the same stationary detector. Lengths are
weighted by the actual durations of the four available letters.
-/
namespace Rule30.Two.Feedback.Control
open Recurrent Recurrent.Line Wall Routing.Op

namespace Dense
variable {r s : Row} {n : Nat} {qs : List Nat}

theorem pins (a : qs.all safe=true) (h : Pins r n s) :
    Pins (load qs r) (19*qs.length+n) (load qs s) := by
  induction qs with
  | nil => rw [List.length_nil,Nat.mul_zero,Nat.zero_add];exact h
  | cons q qs ih =>
    rw [List.all_cons,Bool.and_eq_true] at a
    rw [List.length_cons,show 19*(qs.length+1)+n=19+(19*qs.length+n) by omega]
    exact preserve (shielded a.1) (ih a.2)

theorem tail (a : qs.all safe=true) (h : Tail r n) : Tail (load qs r) (n+qs.length) := by
  induction qs with
  | nil => exact h
  | cons q qs ih =>
    rw [List.all_cons,Bool.and_eq_true] at a
    exact op_tail (ih a.2) (shielded a.1)

theorem fixed (a : qs.all safe=true) (h : Pad.Fixed r n) : Pad.Fixed (load qs r) (n+qs.length) := by
  induction qs with
  | nil => exact h
  | cons q qs ih =>
    rw [List.all_cons,Bool.and_eq_true] at a
    apply Pad.pull _ (ih a.2)
    intro i l
    have e := (Routing.Op.ready (shielded a.1) (load qs r)).2 i l
    change run _ 13 (i+13-19)=_ at e
    rw [show i+13-19=i-6 by omega] at e
    exact e
end Dense

namespace Cross
def strip (w : Program) (d : Nat) := load w (Line.clock d stripe)

private theorem pins (w : Program) (d : Nat) :
    Pins (strip w d) (19*(42*cost w)+19*d) (load w ground) := by
  induction w with
  | nil => rw [cost,Nat.mul_zero,Nat.zero_add];exact command_word _ _
  | cons q w ih =>
    rw [cost,strip,load,load,runOne,runOne,time]
    split
    · rw [show 19*(42*(2+cost w))+19*d=
          19*codes.length+(19*42+(19*(42*cost w)+19*d)) by
          rw [show codes.length=42 by decide];omega]
      exact Dense.pins safe (Pad.preserve_clock ih 42)
    rw [show 19*(42*(1+cost w))+19*d=19+(19*41+(19*(42*cost w)+19*d)) by omega]
    exact preserve (cmd_safe (old q)) (Pad.preserve_clock ih 41)

private theorem tail (w : Program) : Tail (load w ground) (42*cost w) := by
  induction w with
  | nil => exact fun _ _ => rfl
  | cons q w ih =>
    rw [cost,load,runOne,time]
    split
    · rw [show 42*(2+cost w)=42*cost w+42+codes.length by
          rw [show codes.length=42 by decide];omega]
      exact Dense.tail safe (clock_tail ih 42)
    rw [show 42*(1+cost w)=42*cost w+41+1 by omega]
    exact op_tail (clock_tail ih 41) (cmd_safe (old q))

theorem fixed (w : Program) (d : Nat) : Pad.Fixed (strip w d) (42*cost w+d) := by
  induction w with
  | nil =>
    rw [cost,Nat.mul_zero,Nat.zero_add]
    exact Parity.clock_tail_stripe _
  | cons q w ih =>
    rw [cost,strip,load,runOne,time]
    split
    · rw [show 42*(2+cost w)+d=42*cost w+d+42+codes.length by
          rw [show codes.length=42 by decide];omega]
      exact Dense.fixed safe (Pad.pull_clock ih 42)
    rw [show 42*(1+cost w)+d=42*cost w+d+41+1 by omega]
    apply Pad.pull _ (Pad.pull_clock ih 41)
    intro i l
    have e := (Routing.Op.ready (cmd_safe (old q)) (Line.clock 41 (strip w d))).2 i l
    change run _ 13 (i+13-19)=_ at e
    rw [show i+13-19=i-6 by omega] at e
    exact e

def check (d : Nat) : Program → Bool
  | [] => true
  | q::w => Guard.check (strip (q::w) d) (42*cost (q::w)) d && check d w

def delay (w : Program) :=
  if check (compact (cost w)) w then compact (cost w) else fallback (cost w)

structure Clear (w : Program) (d : Nat) : Prop where
  phase : d%8=7
  room : 294*cost w≤6*d
  valid : (6≤d ∧ 514290*cost w≤6*d) ∨ check d w=true

theorem clears (w : Program) : Clear w (delay w) := by
  unfold delay compact fallback
  split
  · exact ⟨by omega,by omega,Or.inr (by assumption)⟩
  exact ⟨by omega,by omega,Or.inl ⟨by omega,by omega⟩⟩

variable {u w : Program} {q : Symbol} {d : Nat}

theorem Clear.next (a : Clear (q::w) d) : Clear w d := by
  have l := a.room
  rw [cost] at l
  refine ⟨a.phase,by omega,?_⟩
  rcases a.valid with ⟨u,h⟩|h
  · rw [cost] at h
    exact Or.inl ⟨u,by omega⟩
  rw [check,Bool.and_eq_true] at h
  exact Or.inr h.2

theorem Clear.suffix (a : Clear (u++w) d) : Clear w d := by
  induction u with
  | nil => exact a
  | cons q u ih => exact ih (Clear.next (q:=q) a)

theorem Clear.guarded (a : Clear w d) (h : 0<cost w) :
    Guard.Clear (strip w d) (42*cost w) d := by
  cases w with
  | nil => cases h
  | cons q w =>
    rcases a.valid with ⟨l,h⟩|h
    · exact Guard.far (pins _ _) (tail _) l (by omega)
    rw [check,Bool.and_eq_true] at h
    exact Guard.checked (by have := a.room;omega) h.1

end Cross
end Rule30.Two.Feedback.Control
