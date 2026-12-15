import Rule30.TwoFeedbackCrossTrace

/-!
Arbitrary four-state automata and a shorter controlled toggle at
fixed times on the original packet. Each transition leaves the
entire unread tape in the format expected by the next one.
-/
namespace Rule30.Two.Feedback.Control.Cross
open Recurrent (frame)

variable {r y : Row} {w : Program} {l : Level}

theorem Live.route (f : Level → Level) (a : Live r (compile f++w) y l) :
    Live (frame r 504) w y (f l) := by
  have e := a.execute
  rw [(compiler f).1,(compiler f).2] at e
  exact e

/-- On all four inputs, preserve Y and toggle PC exactly when Y=0. -/
def turn : Program := [0,3,3]

theorem turns (i : Level) :
    cost turn=5 ∧ low (eval turn i)=low i ∧
    high (eval turn i)=(if low i then high i else !high i) := by
  decide +revert +kernel

theorem Live.toggle (a : Live r (turn++w) y l) :
    Live (frame r 210) w y (eval turn l) ∧
    frame r 210 40=low l ∧ frame r 210 77=(if low l then high l else !high l) := by
  have e := a.execute
  rw [(turns l).1] at e
  exact ⟨e,e.read.1.trans (turns l).2.1,e.read.2.1.trans (turns l).2.2⟩

/-- The predicate may inspect both bits. Each arm independently
specifies the next PC and the next value of Y at the bottom. -/
def dispatch {Q : Type} (next : Q → Q) (g : Q → Level → Bool)
    (i j : Q → Level) (accept : Q → Level → Bool) : Course Q where
  next := next
  transfer q l := if g q l then i q else j q
  accept := accept

variable {A : Type} (step : A → Level → Level)

def stream : List A → Program
  | [] => []
  | a::u => compile (step a)++stream u

theorem fixed_time (u : List A) : cost (stream step u)=12*u.length := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    rw [stream,add,(compiler _).1,ih,List.length_cons]
    omega

theorem acts (u : List A) (i : Level) :
    eval (stream step u) i=u.foldl (fun k a => step a k) i := by
  induction u generalizing i with
  | nil => rfl
  | cons a u ih =>
    rw [stream,compose,(compiler _).2,ih,List.foldl_cons]

theorem Live.automaton (u : List A) (i : Level)
    (a : Live r (stream step u++w) y i) :
    Live (frame r (504*u.length)) w y (u.foldl (fun k a => step a k) i) := by
  have e := a.execute
  rw [fixed_time,acts,← Nat.mul_assoc] at e
  exact e

end Rule30.Two.Feedback.Control.Cross
