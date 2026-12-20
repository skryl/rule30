import Rule30.BobbinLogicTailInfer

/-! Project two repeated populations to a graph of normalized words.
A divider consumes five copies with one initial cursor shift per copy.
A multiplier ends with five copies of a neutral unit. The intervening
paths may be arbitrarily long. The graph enumeration is independent
native code in research/bobbin/logic_return/tail_pulse.cpp. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Pulse
open Action (rep below)
open Drift (Sends)
open Normal (move)
set_option Elab.async false

def profile (w : Tape) := send 0 w

def emit (x : State) (p : Digit) := move p x.ones

def many (x : State) (p : Digit) : Nat → Tape
  | 0 => []
  | n+1 => emit x p ++ many x (p+x.write) n

theorem emitted (w : Tape) (p : Digit) :
    send p w=⟨p+(profile w).write,emit (profile w) p⟩ :=
  Ages.Fold.translate p w

theorem expand (w : Tape) (p : Digit) (n : Nat) :
    (send p (rep w n)).ones=many (profile w) p n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    rw [rep,send.append,emitted w]
    change _ ++ (send _ (rep _ _)).ones=_
    rw [ih];rfl

theorem five (w : Tape) (h : (profile w).write=0) :
    profile (rep w 5)=⟨0,rep (profile w).ones 5⟩ := by
  have r (n : Nat) : profile (rep w n)=⟨0,rep (profile w).ones n⟩ := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change send 0 (rep _ _)=_
      rw [rep,send.append,show (send 0 w).write=0 from h]
      change pre _ (profile (rep w n))=_
      rw [ih];rfl
  exact r _

/-- Translating a word back by a digit and its cursor forward by
the same digit leaves both the ordinary and the fivefold rows fixed. -/
def reduce (x : State) (i : Digit) : State := ⟨x.write,move (0-i) x.ones⟩

theorem cancel (p i : Digit) (x : State) :
    emit (reduce x i) (p+i)=emit x p := by
  simp only [emit,reduce,move,List.map_map]
  exact congrArg (fun f => x.ones.map f) (funext (fun j =>
    (show ∀p i j : Digit,p+i+(0-i+j)=p+j by decide) p i j))

theorem cancelCopies (p i : Digit) (x : State) (n : Nat) :
    many (reduce x i) (p+i) n=many x p n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    rw [many,many,cancel]
    change _ ++ many (reduce x i) (p+i+x.write) n=_
    rw [show ∀p i d : Digit,p+i+d=p+d+i by decide,ih]

theorem relative (p a b : Digit) (x y : State) (k : Nat) :
    many (reduce x a) (p+b+(a-b)) k=many x p k ∧
    emit (reduce y b) (p+b)=emit y p := by
  rw [show ∀p i j : Digit,p+j+(i-j)=p+i by decide,cancelCopies,cancel]
  exact ⟨rfl,rfl⟩

/-- Ordinary transitions between the division or multiplication events. -/
inductive Path : State → Tape → State → Prop where
  | nil (a) : Path a [] a
  | step {x y : State} {p : Digit} {s : Tape} (h : x.write=0)
      (t : Path (profile (emit x p)) s y) : Path x (p::s) y

theorem travel {s u v : Tape} (h : Sends s u s v) : Path (profile u) s (profile v) := by
  induction s generalizing u with
  | nil =>
    have g : u=v := h.2
    rw [g];exact Path.nil _
  | cons p s ih =>
    obtain ⟨a,b⟩ := h
    rw [Action.act,emitted] at a
    rw [below,emitted] at b
    exact Path.step ((show ∀p j : Digit,p+j=p → j=0 by decide) _ _ (List.cons.inj a).1)
      (ih ⟨(List.cons.inj a).2,b⟩)

def Divider (s : Tape) (x : State) :=
  x.write≠0 ∧ ∃p t,s=p::t ∧ Path (profile (many x p 5)) t x

def Multiplier (s : Tape) (x : State) :=
  x.write=0 ∧ ∃t p z,s=t++[p] ∧ Path x t z ∧ z.write=0 ∧
    profile (emit z p)=⟨0,rep x.ones 5⟩

theorem divide {s u : Tape} (r : (profile u).write≠0) (g : s≠[])
    (h : Sends s (rep u 5) s u) : Divider s (profile u) := by
  cases s with
  | nil => contradiction
  | cons p s =>
    obtain ⟨a,b⟩ := h
    rw [Action.act,expand] at a
    rw [below,expand] at b
    exact ⟨r,p,s,rfl,travel ⟨(List.cons.inj a).2,b⟩⟩

theorem multiply {s u : Tape} (r : (profile u).write=0) (g : s≠[])
    (h : Sends s u s (rep u 5)) : Multiplier s (profile u) := by
  have m := travel h
  rw [five u r] at m
  have h' : ∀x z : State,∀w : Tape, Path x w z → w≠[] →
      ∃t p v,w=t++[p] ∧ Path x t v ∧ v.write=0 ∧ profile (emit v p)=z := by
    intro x z w e
    induction e with
    | nil => intro a;contradiction
    | @step x y p t a b ih =>
      intro _
      by_cases n : t=[]
      · subst t
        cases b
        exact ⟨[],p,x,rfl,Path.nil _,a,rfl⟩
      obtain ⟨s,q,v,c,d,f,l⟩ := ih n
      exact ⟨p::s,q,v,by rw [c];rfl,Path.step a d,f,l⟩
  exact ⟨r,h' _ _ _ m g⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Pulse
