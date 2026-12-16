import Rule30.QueueVetoWireCapacity

/-! Program arbitrary prescribed literal tap values by
choosing the source symbols in order. Every later extension
leaves every prescribed value intact. -/
namespace Rule30.QueueVeto.Wire
open Rotor.Front.Pair.Compass
open Queue.Tower.Sentry.Canal
open Queue.Fast (Clock)
open Pulse (Word)

def spell (polarity : Word → Bool) (p : Word) : Word → Word
  | [] => []
  | h::t =>
    let b := polarity p ^^ h
    b::spell polarity (p++[b]) t

theorem length (f : Word → Bool) (p w : Word) : (spell f p w).length=w.length := by
  induction w generalizing p with
  | nil => rfl
  | cons h t ih => rw [spell,List.length_cons,ih,List.length_cons]

def Shows (x : Row) (c : Clock) (step j : Nat) : Word → Prop
  | [] => True
  | h::t => x (c.tap j)=h ∧ Shows x c step (j+step) t

private theorem layout {c : Clock} {x : Row} {step r : Nat}
    {f : Word → Bool} {accept : Word → Prop}
    (assign : ∀ p b w,accept (p++b::w) →
      x (c.tap (r+step*p.length))=(f p ^^ b)) (p w t : Word)
    (h : accept (p++(spell f p w++t))) :
    Shows x c step (r+step*p.length) w := by
  induction w generalizing p with
  | nil => trivial
  | cons a w ih =>
    rw [spell,List.cons_append] at h
    constructor
    · have e := assign _ _ _ h
      rwa [show ∀ a b : Bool, (a ^^ (a ^^ b))=b by decide] at e
    have u := ih (p++[f p ^^ a]) (by rw [List.append_assoc];exact h)
    rw [List.length_append,show [f p ^^ a].length=1 from rfl,Nat.mul_succ,←Nat.add_assoc] at u
    exact u

variable {c : Clock} {x : Row} {k m : Nat}

theorem binaryProgram (p w t : Word)
    (h : Queue.Binary.parse c m x k (p++(spell (binaryBias c k) p w++t))=true) :
    Shows x c 1 (k+p.length+1) w := by
  have z := layout (c:=c) (x:=x) (step:=1) (r:=k+1)
    (accept:=fun v => Queue.Binary.parse c m x k v=true)
    (f:=binaryBias c k) (fun p b w s => by
      rw [show k+1+1*p.length=k+p.length+1 by omega]
      exact binary s) p w t h
  rwa [show k+1+1*p.length=k+p.length+1 by omega] at z

theorem queueProgram (p w t : Word)
    (h : c.parse x k (p++(spell (queueBias c k) p w++t))=true) :
    Shows x c 3 (k+3*p.length+1) w := by
  have z := layout (c:=c) (x:=x) (step:=3) (r:=k+1)
    (accept:=fun v => c.parse x k v=true)
    (f:=queueBias c k) (fun p b w s => by
      rw [show k+1+3*p.length=k+3*p.length+1 by omega]
      exact queue s) p w t h
  rwa [show k+1+3*p.length=k+3*p.length+1 by omega] at z

theorem Shows.read {s a : Nat} {w : Word} (h : Shows x c s a w)
    (i : Nat) (l : i<w.length) : x (c.tap (a+s*i))=w[i] := by
  induction w generalizing a i with
  | nil => simp at l
  | cons b w ih =>
    rw [Shows] at h
    cases i with
    | zero => simpa using h.1
    | succ i =>
      rw [Nat.mul_succ,Nat.add_comm _ s,←Nat.add_assoc]
      exact ih h.2 i (by simp at l;omega)

end Rule30.QueueVeto.Wire
