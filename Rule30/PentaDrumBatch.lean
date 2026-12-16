import Rule30.PentaDrumEmit

namespace Rule30.Penta.Drum
open Rule30.Two.Feedback
open Rule30.Two.Feedback.Five (Held Live packet load act eval)
open Five.Dwell (profile)
open HiddenTile.Ivy.Fifo (Word)
open Rail (Pair Frame Slot frame pair remove dual)
set_option Elab.async false
set_option maxRecDepth 4096
variable {x y : Row} {s t : Digit} {b c : Bool} {u v : Word}
variable {P : Tape} {L : List Slot}
open Cord (Ready runPlain record play plain symbol step tap)
variable {z : Slot} {p q : Pair}

theorem head (h : Ready x s) (P : Tape) (b c : Bool) (z : Slot)
    (L : List Slot) (U : Train) :
    ∃y,visit P (beginAt x b c (z::L) U)=
      (beginAt y (stateAfter b c z) false L
        (U ++ loadSlots c (Rail.children P s z)),b && c)
      ∧ Ready y (Rail.after s z) := by
  obtain ⟨y,e,g⟩ := emit h P b c z (loadSlots false L ++ U)
  refine ⟨y,?_,g⟩
  rw [beginAt,front,List.cons_append,e,List.append_assoc];rfl

theorem batch (h : Ready x s) (P : Tape) (b c : Bool) (L : List Slot) (U : Train) :
    ∃y,walk P L.length (beginAt x b c L U)=
      ⟨y,dual (emptyFlag b c L),U ++ loadSlots c (Rail.descend P s L)⟩ ∧
      Ready y (eval (Rail.commands P L) s) := by
  induction L generalizing x b c s U with
  | nil =>
    have e : emptyFlag b c []=b := by cases b <;> cases c <;> rfl
    rw [e,Rail.descend,show loadSlots c []=[] by rfl,List.append_nil]
    exact ⟨x,rfl,h⟩
  | cons z L ih =>
    obtain ⟨y,f,g⟩ := head h P b c z L U
    obtain ⟨v,d,a⟩ := ih g (stateAfter b c z) false
      (U ++ loadSlots c (Rail.children P s z))
    rw [Rail.head,Five.compose,Rail.phase]
    refine ⟨v,?_,a⟩
    rw [List.length_cons,walk,f]
    simp only [d,tick,Rail.descend,join c _ _ (populated P s z),List.append_assoc]



theorem signals (h : Ready x s) (P : Tape) (b c : Bool)
    (L : List Slot) (U : Train) (i : Nat) (l : i<L.length) :
    pulse P (beginAt x b c L U) i=(b && c && decide (i=0)) := by
  induction L generalizing x b c s i U with
  | nil => simp at l
  | cons z L ih =>
    obtain ⟨y,f,g⟩ := head h P b c z L U
    cases i with
    | zero => rw [pulse,walk,f];simp
    | succ i =>
      have r := ih g (stateAfter b c z) false
        (U ++ loadSlots c (Rail.children P s z)) i (by simpa using l)
      rw [pulse,walk,f]
      simp only [pulse,Bool.and_false,Bool.false_and] at r
      simpa using r


end Rule30.Penta.Drum
