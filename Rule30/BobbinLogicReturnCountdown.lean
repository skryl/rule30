import Rule30.BobbinLogicReturnAction

/-! A uniform decrement by one would impose an exact periodic
trajectory of write phases on the empty-register input. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Stack.Countdown
open Action (act below rep)
set_option Elab.async false

structure Format where
  p : Digit
  l : Tape
  u : Tape
  r : Tape

def Format.word (f : Format) (n : Nat) := f.l++rep f.u n++f.r
def Format.state (f : Format) (n : Nat) : State := ⟨f.p,f.word n⟩

variable {f : Format} {h : Nat} {s t a b : Tape}

def Counts (f : Format) (h : Nat) :=
  ∀n, Alike (turns (f.state (n+1)) h) (f.state n)

theorem cancel {w : Tape} (e : act w a=act w b) : a=b := by
  have k : b.length=a.length := by
    rw [←Action.length w b,←e,Action.length]
  have c := (Action.inverse w a a.length rfl).1
  have d := (Action.inverse w b a.length k).1
  rw [Action.append,e,←Action.append,d] at c
  exact c.symm

/-- Every ordinary execution has an entering phase sequence. -/
theorem execution (p : Digit) (w : Tape) (h : Nat) :
    ∃s : Tape, s.length=h ∧ p::act w s=s++[(turns ⟨p,w⟩ h).write] := by
  induction h generalizing p w with
  | zero => exact ⟨[],rfl,rfl⟩
  | succ h ih =>
    obtain ⟨s,k,e⟩ := ih (send p w).write (send p w).ones
    refine ⟨p::s,by simp [k],?_⟩
    rw [Nat.add_comm h 1,turns.add,act,List.cons_append]
    exact congrArg (List.cons p) e

def Walk (f : Format) (s : Tape) (n k : Nat) :=
  f.p::act (f.word (n+k)) s=s++[f.p] ∧ Same (below (f.word (n+k)) s) (f.word n)

theorem Walk.join {n j k : Nat} (a : Walk f s (n+j) k) (b : Walk f t n j) :
    Walk f (s++t) n (j+k) := by
  refine ⟨?_,?_⟩
  · rw [←Nat.add_assoc,Action.extend,←List.cons_append,a.1,a.2,
        List.append_assoc,List.singleton_append,b.1,List.append_assoc]
  rw [←Nat.add_assoc,Action.below.append]
  exact (a.2.sectionAt _).trans b.2

def Quiet (w : Tape) (h : Nat) := ∀s : Tape, s.length=h → act w s=s

theorem repeatQuiet (f : Format) (h k : Nat) : Quiet (rep f.u (5^h*k)) h := by
  intro s l
  rw [Action.rep.mul]
  exact (Scale.copies ⟨Action.order f.u s h l,rfl⟩ k).1

theorem together {n : Nat} (c : Counts f h) {m : Nat} (q : Quiet (rep f.u m) h) :
    ∃s : Tape, s.length=h ∧ Walk f s n 1 ∧ Walk f s (m+n) 1 := by
  obtain ⟨s,k,e⟩ := execution f.p (f.word (n+1)) h
  have d (i : Nat) := c i
  change f.p::act (f.word (n+1)) s=s++[(turns (f.state (n+1)) h).write] at e
  rw [(d n).1] at e
  have b : f.p::act (f.word (m+n+1)) s=s++[f.p] := by
    rw [Nat.add_assoc,Format.word,Action.rep.add,Action.append,Action.append,Action.append,
        q _ (by rw [Action.length,k])]
    rw [Format.word, Action.append, Action.append] at e
    exact e
  have a (i : Nat) (z : f.p::act (f.word (i+1)) s=s++[f.p]) : Walk f s i 1 := by
    have g : turns (f.state (i+1)) h=⟨f.p,below (f.word (i+1)) s⟩ := by
      rw [←k]; exact Scale.closes z
    have y := (d i).2
    rw [g] at y
    exact ⟨z,y⟩
  exact ⟨s,k,a n e,a (m+n) b⟩

theorem pairs (c : Counts f h) {m : Nat} (q : Quiet (rep f.u m) h) (k : Nat) :
    ∃s : Tape,s.length=h*k ∧ Walk f s 0 k ∧ Walk f s m k := by
  induction k with
  | zero => exact ⟨[],rfl,⟨rfl,Same.refl _⟩,⟨rfl,Same.refl _⟩⟩
  | succ k ih =>
    obtain ⟨t,l,x,y⟩ := ih
    obtain ⟨s,u,a,b⟩ := together (n:=k) c q
    rw [←Nat.zero_add k] at a
    refine ⟨s++t,by rw [List.length_append,l,u,Nat.mul_succ,Nat.add_comm],a.join x,b.join y⟩

/-- A power invisible on each h-sweep operation is still invisible
on the entire return of a countdown by that many units. -/
theorem common (c : Counts f h) {m : Nat} (q : Quiet (rep f.u m) h) :
    ∃s : Tape, s.length=h*m ∧ Walk f s 0 m ∧ Walk f s m m ∧
      act (rep f.u m) (act f.l s)=act f.l s ∧
      f.p::act (f.word 0) s=s++[f.p] := by
  obtain ⟨s,k,a,b⟩ := pairs c q m
  refine ⟨s,k,a,b,?_⟩
  have e := (List.cons.inj (a.1.trans b.1.symm)).2
  rw [Nat.zero_add,Format.word,Format.word,Action.rep.add,
      Action.append,Action.append,Action.append,Action.append,Action.append] at e
  have v := cancel (cancel e)
  refine ⟨v.symm,?_⟩
  have z := a.1
  rw [Nat.zero_add,Format.word,Action.append,Action.append,←v] at z
  simpa only [Format.word,rep,List.append_nil,Action.append] using z

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Stack.Countdown
