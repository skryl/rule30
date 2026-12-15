import Rule30.TwoFeedbackQuadInput
import Rule30.TwoFeedbackGuard

/-! A finite stripe and a verified detector guard for every four-state tape. -/
namespace Rule30.Two.Feedback.Quad
open Recurrent Recurrent.Line Wall Routing.Op

def tape (qs : Pad.Letters) (d : Nat) := load qs (Line.clock d stripe)

private theorem pins (qs : Pad.Letters) (d : Nat) :
    Pins (tape qs d) (19*(42*qs.length)+19*d) (load qs ground) := by
  induction qs with
  | nil => rw [List.length_nil,Nat.mul_zero,Nat.zero_add];exact command_word _ _
  | cons q qs ih =>
    have eq : (Quad.head q).width=19 := by unfold Quad.head;split <;> rfl
    rw [List.length_cons,show 19*(42*(qs.length+1))+19*d=
        (Quad.head q).width+(19*41+(19*(42*qs.length)+19*d)) by omega]
    exact preserve (safe_head q) (Pad.preserve_clock ih 41)

theorem fixed (qs : Pad.Letters) (d : Nat) : Pad.Fixed (tape qs d) (42*qs.length+d) := by
  induction qs with
  | nil =>
    rw [List.length_nil,Nat.mul_zero,Nat.zero_add]
    exact Parity.clock_tail_stripe _
  | cons q qs ih =>
    rw [List.length_cons,show 42*(qs.length+1)+d=42*qs.length+d+41+1 by omega]
    apply Pad.pull _ (Pad.pull_clock ih 41)
    intro i l
    have e := (Routing.Op.ready (safe_head q) (Line.clock 41 (tape qs d))).2 i l
    have a : (Quad.head q).ticks=13 := by unfold Quad.head;split <;> rfl
    have b : (Quad.head q).width=19 := by unfold Quad.head;split <;> rfl
    rw [Routing.Op.turn,a,b,show i+↑(13:Nat)-↑(19:Nat)=i-6 by omega] at e
    exact e

def check (d : Nat) : Pad.Letters → Bool
  | [] => true
  | q::qs => Guard.check (tape (q::qs) d) (42*(q::qs).length) d && check d qs

def compact (n : Nat) := 10+56*n
def fallback (n : Nat) := 10+85720*n

def delay (qs : Pad.Letters) :=
  if check (compact qs.length) qs then compact qs.length else fallback qs.length

structure Clear (qs : Pad.Letters) (d : Nat) : Prop where
  phase : d%8=2
  room : 294*qs.length≤6*d
  valid : (6≤d ∧ 514290*qs.length≤6*d) ∨ check d qs=true

theorem clears (qs : Pad.Letters) : Clear qs (delay qs) := by
  unfold delay compact fallback
  split
  · exact ⟨by omega,by omega,Or.inr (by assumption)⟩
  exact ⟨by omega,by omega,Or.inl ⟨by omega,by omega⟩⟩

variable {qs : Pad.Letters} {q : Instruction} {d : Nat}

theorem Clear.tail (a : Clear (q::qs) d) : Clear qs d := by
  have l := a.room
  rw [List.length_cons] at l
  refine ⟨a.phase,by omega,?_⟩
  rcases a.valid with ⟨u,h⟩|h
  · rw [List.length_cons] at h
    exact Or.inl ⟨u,by omega⟩
  rw [check,Bool.and_eq_true] at h
  exact Or.inr h.2

theorem Clear.guarded (a : Clear (q::qs) d) :
    Guard.Clear (tape (q::qs) d) (42*(q::qs).length) d := by
  rcases a.valid with ⟨l,h⟩|h
  · exact Guard.far (pins _ _) (Quad.tail _) l (by omega)
  rw [check,Bool.and_eq_true] at h
  exact Guard.checked (by have := a.room;omega) h.1

end Rule30.Two.Feedback.Quad
