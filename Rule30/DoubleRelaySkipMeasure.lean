import Rule30.DoubleRelaySkipInput

/-!
At a loop opening recover Y from the observer alone. Count
successful DECY instructions through the first zero test, ignoring
saves and silent frames. A suppression flag can hide an entire
strip, so no width or starting level is supplied to this count.
-/
namespace Rule30.Two.Feedback.Five.Watch.Fold.Skip
open Wire (At site)
open Fixed (Bits)

def tally : List Item → Nat
  | [] => 0
  | (pc,z,_)::rs =>
    match pc with
    | .first | .second => if z=some false then tally rs+1 else 0
    | .save => tally rs
    | _ => 0

def draining (s : Config) := s.pc=.first ∨ s.pc=.second ∨ s.pc=.save

variable {m n : Nat} {x : Row} {q r b c : Bool} {s z : Config}
variable {ys bs : Bits} {rs : List Item} {ps : List Task} {u : Task}

theorem Run.measure (h : Run s rs z) (g : z=finish r) (a : draining s) : tally rs=s.y := by
  induction h with
  | nil =>
    rw [g] at a
    cases r <;> simp [draining,finish] at a
  | @more s z rs v _ ih =>
    obtain ⟨pc,x,y⟩ := s
    change pc=.first ∨ pc=.second ∨ pc=.save at a
    rcases a with rfl|rfl|rfl
    · cases y with
      | zero => rfl
      | succ y =>
        have d := ih g (.inr (.inl rfl))
        exact congrArg Nat.succ d
    · cases y with
      | zero => rfl
      | succ y =>
        have d := ih g (.inr (.inr rfl))
        exact congrArg Nat.succ d
    exact ih g (.inl rfl)

theorem Track.readY (h : Track m x (route ys) q (current ys q) r)
    (f : Observed x (site m (tape (route ys)).length) n rs) : tally rs=amount ys q := by
  rw [(f.unique h.seen).2]
  exact h.stage.move.measure rfl (.inl rfl)

theorem Many.pulses (h : Many u n ps) (e : u.act q=q) :
    (messages ps q).length=(u.emit q).length*n := by
  induction h with
  | nil => rw [Nat.mul_zero];rfl
  | idle _ ih => exact ih
  | more _ ih =>
    rw [messages,List.length_append,e,ih,Nat.mul_succ,Nat.add_comm]

theorem debitPulses (c q : Bool) (bs : Bits) :
    (messages (bank .debit (c::bs) 1) q).length=if q then 0 else 3*value (c::bs) := by
  rw [(strip _ _).pulses (q:=q) rfl]
  cases q
  · rfl
  exact Nat.zero_mul _

theorem suppressed (b c : Bool) (bs : Bits) :
    messages (level b c bs) true=[] := by
  have d : messages (bank .debit (c::bs) 1) true=[] :=
    List.length_eq_zero_iff.mp (debitPulses c true bs)
  have e := ((strip .debit (c::bs)).silent (q:=true) rfl rfl (loop 0)).update
  have a := strip (.pair b) bs
  have g := (a.silent (q:=!b) (by cases b <;> rfl) rfl (loop 0)).update
  have v : messages (bank (.pair b) bs 1) (!b)=[] := by
    apply List.length_eq_zero_iff.mp
    rw [a.pulses (q:=!b) rfl,show ((Task.pair b).emit (!b)).length=0 by cases b <;> rfl,
      Nat.zero_mul]
  rw [level,front,back,List.append_assoc,(combined _ _ _).2,d,e,List.nil_append,
    List.singleton_append,messages,show (Task.choose b).act true=(!b) by cases b <;> rfl,
    (combined _ _ _).2,v,g]
  cases b <;> rfl

theorem activated (b c : Bool) (bs : Bits) :
    3*value (c::bs)≤(messages (level b c bs) false).length := by
  rw [level,front,List.append_assoc,(combined _ _ _).2,List.length_append,
    debitPulses c false]
  simp

end Rule30.Two.Feedback.Five.Watch.Fold.Skip
