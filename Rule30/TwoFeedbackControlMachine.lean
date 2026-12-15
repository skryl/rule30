import Rule30.TwoFeedbackControlAlarm

/-!
An arbitrary finite scheduler can choose one of the 60 maps on
each pass and one of the 16 Boolean tests on exit. It never reads
the running value to choose a tape word. X pays for passes and Y
is a two-bit register. The source is an ordinary DECI / INCI machine.
-/
namespace Rule30.Two.Feedback.Control
open Recurrent Recurrent.Line Wall

structure Schedule (Q : Type) where
  next : Q → Q
  transfer : Q → Level → Level
  valid : ∀ q, Allowed (transfer q)
  accept : Q → Level → Bool

inductive PC (Q : Type) where
  | test (q : Q)
  | scan (q : Q) (i : Level)
  | fill (q : Q) (k : Level)
  | check (q : Q) (i : Level)
  | stop | sink
  deriving DecidableEq, Repr

variable {Q : Type}

def target (q : Q) (k : Level) : PC Q := if k=0 then .test q else .fill q (k-1)

def source (q : Q) (x : Nat) (l : Level) : Config (PC Q) := ⟨.test q,x,l.val⟩

namespace Schedule
variable (p : Schedule Q)

def program : PC Q → Instr (PC Q)
  | .test q => .decX (.scan q 0) (.check q 0)
  | .scan q i => .decY (.scan q (i+1)) (target (p.next q) (p.transfer q i))
  | .fill q k => .incY (target q k)
  | .check q i => .decY (.check q (i+1)) (if p.accept q i then .stop else .sink)
  | .stop => .halt
  | .sink => .decY .sink .sink

def word (q : Q) := compile (p.transfer q)

def trace (q : Q) : Nat → Word
  | 0 => compile (classify false (fun i => !p.accept q i))
  | x+1 => p.word q ++ trace (p.next q) x

def decideRun (q : Q) (l : Level) : Nat → Bool
  | 0 => p.accept q l
  | x+1 => decideRun (p.next q) (p.transfer q l) x

theorem length (q : Q) (x : Nat) : x+6≤(p.trace q x).length ∧ (p.trace q x).length≤7*x+6 := by
  induction x generalizing q with
  | zero => rw [trace,(uniform _ _).1];decide
  | succ x ih =>
    have h := ih (p.next q)
    obtain ⟨a,b,_⟩ := compiler (p.valid q)
    rw [trace,List.length_append,word]
    omega

theorem output (q : Q) (x : Nat) (l : Level) :
    eval (p.trace q x) l=pair false (!p.decideRun q l x) := by
  induction x generalizing q l with
  | zero => rw [trace,(uniform _ _).2];rfl
  | succ x ih => rw [trace,compose,word,(compiler (p.valid q)).2.2.2,ih,decideRun]

theorem alarm {r : Row} {q : Q} {x d : Nat} {l : Level}
    (a : Live r (p.trace q x) l d) (t : Nat) :
    detector.fires (run (board r (p.trace q x) d) t) ↔
      t=13*distance (p.trace q x) d+4 ∧ p.decideRun q l x=true := by
  have h : low (eval (p.trace q x) l)=false := by rw [p.output,(read_bits _ _).1]
  have e : ∀ b : Bool, pair false (!b)=0 ↔ b=true := by decide
  rw [a.alarm h,p.output,e]

theorem quiet {r : Row} {q : Q} {x d t : Nat} {l : Level}
    (a : Live r (p.trace q x) l d) (h : t≤546*(p.trace q x).length) :
    ¬detector.fires (run (board r (p.trace q x) d) t) := by
  rw [p.alarm a,distance]
  omega

theorem transition {r : Row} {q : Q} {x d : Nat} {l : Level}
    (a : Live r (p.trace q (x+1)) l d) :
    Live (frame r (42*(p.word q).length)) (p.trace (p.next q) x) (p.transfer q l) d ∧
    run (board r (p.trace q (x+1)) d) (546*(p.word q).length)=
      board (frame r (42*(p.word q).length)) (p.trace (p.next q) x) d := by
  rw [trace] at a ⊢
  have h := a.visit
  rw [word,(compiler (p.valid q)).2.2.2] at h
  exact h

inductive View : Config (PC Q) → Row → Prop where
  | launch {r q x l d} (a : Live r (p.trace q x) l d) :
      View (source q x l) (board r (p.trace q x) d)
  | scan {r q x l d} {i : Level} (a : Live r (p.trace q (x+1)) l d) (h : i.val≤l.val) :
      View ⟨.scan q i,x,l.val-i.val⟩ (run (board r (p.trace q (x+1)) d) (1+i.val))
  | fill {r q x l d i} (a : Live r (p.trace q (x+1)) l d) (h : i<(p.transfer q l).val) :
      View ⟨.fill (p.next q) ⟨(p.transfer q l).val-i-1,by omega⟩,x,i⟩
        (run (board r (p.trace q (x+1)) d) (2+l.val+i))
  | check {r q l d} {i : Level} (a : Live r (p.trace q 0) l d) (h : i.val≤l.val) :
      View ⟨.check q i,0,l.val-i.val⟩ (run (board r (p.trace q 0) d) (1+i.val))
  | stop {r q l d} (a : Live r (p.trace q 0) l d) (h : p.accept q l=true) :
      View ⟨.stop,0,0⟩ (run (board r (p.trace q 0) d) (2+l.val))
  | sink {u y} (a : ∀ t, ¬detector.fires (run u t)) : View ⟨.sink,0,y⟩ u

end Schedule
end Rule30.Two.Feedback.Control
