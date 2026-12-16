import Rule30.PentaDrumGate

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

/-- Keep a pair that is high exactly while all slots in this generation were blank. -/
def absorb (y : Row × Pair) : Frame → Row × Pair
  | [] => y
  | p::w => absorb (gate y.1 y.2 (swap p)) w

def inactive : Frame → Bool
  | [] => true
  | p::w => (!p.1 && inactive w)

theorem clear (z : Slot) : inactive (Rail.frame z)=(!z.isSome) := by
  cases z <;> decide +revert +kernel

theorem once (h : Ready x 0) (b c : Bool) :
    ∃y,gate x (dual b) (dual c)=(y,dual (b && c)) ∧ Ready y 0 := by
  obtain ⟨r,g⟩ := andGate h b c
  exact ⟨_,Prod.ext rfl g,r⟩


theorem push (x : Row) (b a : Bool) (w : Word) :
    absorb (x,dual b) ((a::w).map dual)=
    absorb (gate x (dual b) (swap (dual a))) (w.map dual) := rfl

theorem extend (b a : Bool) (w : Word) :
    (b && inactive ((a::w).map dual))=((b && !a) && inactive (w.map dual)) :=
  (Bool.and_assoc b (!a) (inactive (w.map dual))).symm

theorem valid (h : Ready x 0) (w : Word) (b : Bool) :
    ∃y,absorb (x,dual b) (w.map dual)=(y,dual (b && inactive (w.map dual))) ∧
    Ready y 0 := by
  induction w generalizing b x with
  | nil =>
    rw [List.map_nil,inactive,Bool.and_true]
    exact ⟨x,rfl,h⟩
  | cons a w ih =>
    obtain ⟨y,e,r⟩ := once h b (!a)
    have f : gate x (dual b) (swap (dual a))=(y,dual (b && !a)) :=
      (congrArg (gate x (dual b)) (invert a)).trans e
    obtain ⟨v,go,g⟩ := ih r (b && !a)
    refine ⟨v,?_,g⟩
    exact (push x b a w).trans ((congrArg (fun t => absorb t (w.map dual)) f).trans
      (go.trans (congrArg (fun t => (v,dual t)) (extend b a w).symm)))

theorem fold (h : Ready x 0) (z : Slot) (b : Bool) :
    ∃y,absorb (x,dual b) (Rail.frame z)=(y,dual (b && !z.isSome)) ∧ Ready y 0 := by
  rw [←clear]
  cases z <;> apply valid h

end Rule30.Penta.Drum
