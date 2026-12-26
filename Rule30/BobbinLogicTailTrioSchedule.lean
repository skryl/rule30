import Rule30.BobbinLogicTailTrioTimer

/-! A calendar of two-way arithmetic operations. Every branch depends
on the live operand. The initial controls do not take a branch sequence.
The schedule length is still chosen before execution. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Trio.Hold
open Drift (Sends)
open HiddenTile.Ivy.Fifo (Word)
open Action (act below)
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 1900000

structure Instruction where
  d : Code
  fixed : duration d = 100
  fit : ∀b, (fromChoice d (index b)).length = (rest 46).length

def exampleOp : Instruction := ⟨table,by decide +kernel,by decide +kernel⟩

abbrev Program := Nat → Instruction

/-- The bits record a verified trace. The installer never reads them. -/
inductive Steps (p : Program) : Nat → Nat → Word → Nat → Prop
  | done {t x} : Steps p t x [] x
  | step {t x b w y}
      (h : Steps p (t+1) (Factor.eval ((p t).d (index b)) x) w y) :
      Steps p t (5*x + digit (index b)) (b::w) y

variable {p : Program} {t x y : Nat} {a b w : Word}

theorem Steps.empty (h : Steps p t x [] y) : y=x := by
  cases h
  rfl

theorem Steps.split (h : Steps p t x (a++b) y) :
    ∃z, Steps p t x a z ∧ Steps p (t+a.length) z b y := by
  induction a generalizing t x with
  | nil => exact ⟨x,.done,h⟩
  | cons i a ih =>
    rw [List.cons_append] at h
    cases h with
    | step g =>
      obtain ⟨z,u,v⟩ := ih g
      rw [List.length_cons,show t+(a.length+1) = t+1+a.length by omega]
      exact ⟨z,.step u,v⟩

structure Pair where
  west : Tape
  east : Tape

def Pair.load (f : Pair) (u : Tape) := f.west ++ u ++ f.east
def Pair.width (f : Pair) := f.west.length + f.east.length

def blank : Site → Tape := fun _ => []
def one (j : Instruction) : Pair :=
  ⟨front j.d 46 blank ++ leftLink,rightLink ++ back j.d 46 blank⟩

def Works (p : Program) (t n : Nat) (f : Pair) :=
  ∀ ⦃x y : Nat⦄ ⦃w : Word⦄ ⦃u v : Tape⦄, Steps p t x w y → w.length=n →
    Sends (trace w) u (trace w) v →
    turns (board (f.load u) x) (100*n)=board v y

theorem single (p : Program) (t : Nat) : Works p t 1 (one (p t)) := by
  intro x y w u v h l g
  cases h with
  | done => contradiction
  | @step t' x b w y j =>
    rw [List.length_cons] at l
    have e : w=[] := List.length_eq_zero_iff.mp (by omega)
    subst w
    rw [j.empty]
    rw [trace,List.flatMap_cons,List.flatMap_nil,List.append_nil] at g
    have c := pass (p t).d 46 blank blank (index b) (admissible b) ((p t).fit b) g x
    rw [(p t).fixed,blank,List.nil_append,List.append_nil] at c
    have f (s : Instruction) (u : Tape) :
        (one s).load u = front s.d 46 blank ++ shell u ++ back s.d 46 blank := by
      simp only [one,Pair.load,shell,List.append_assoc]
    rw [f,Nat.mul_one]
    exact c

def merge (n : Nat) (f g : Pair) : Pair :=
  ⟨f.west ++ later n g.west, later n g.east ++ f.east⟩

theorem layout (f g : Pair) (n : Nat) (u : Tape) :
    (merge n f g).load u =
      f.load (later n g.west ++ u ++ later n g.east) := by
  simp only [Pair.load,merge,List.append_assoc]

theorem between {u v : Tape} (g : Sends (trace (a++b)) u (trace (a++b)) v) :
    ∃z, Sends (trace a) u (trace a) z ∧ Sends (trace b) z (trace b) v := by
  rw [traceJoin,Sends,Action.extend,Action.below.append] at g
  have i := List.append_inj_left g.1 (Action.length _ _)
  rw [i] at g
  exact ⟨_,⟨i,rfl⟩,List.append_cancel_left g.1,g.2⟩

theorem combine {n m : Nat} {f g : Pair}
    (a : Works p t n f) (b : Works p (t+n) m g) :
    Works p t (n+m) (merge n f g) := by
  intro x y w u v h l c
  let w₁ := w.take n
  let w₂ := w.drop n
  have i : w₁.length = n := by rw [show w₁=w.take n from rfl,List.length_take]; omega
  have j : w₂.length = m := by rw [show w₂=w.drop n from rfl,List.length_drop]; omega
  rw [←List.take_append_drop n w] at h c
  obtain ⟨z,q,r⟩ := Steps.split (a:=w₁) (b:=w₂) h
  obtain ⟨s,g₁,g₂⟩ := between (a:=w₁) (b:=w₂) c
  have k := ((deliver n g.west w₁ i).join g₁).join (deliver n g.east w₁ i)
  rw [i] at r
  rw [layout,Nat.mul_add,turns.add,a q i k]
  exact b r j g₂

def program (p : Program) : Nat → Nat → Pair
  | _,0 => ⟨[],[]⟩
  | t,1 => one (p t)
  | t,m+2 =>
    let n := (m+2)/2
    merge n (program p t n) (program p (t+n) (m+2-n))
termination_by _ n => n
decreasing_by all_goals omega

theorem works (p : Program) (t n : Nat) : Works p t n (program p t n) := by
  induction n using Nat.strongRecOn generalizing t with
  | ind n ih =>
    match n with
    | 0 =>
      intro x y w u v h l g
      rw [List.length_eq_zero_iff.mp l] at h g
      cases h
      rw [program,Pair.load,List.nil_append,List.append_nil,Nat.mul_zero,turns]
      exact congrArg (fun z => board z _) g.2
    | 1 => rw [program]; exact single p t
    | m+2 =>
      let k := (m+2)/2
      have c := combine (ih k (by omega) t) (ih (m+2-k) (by omega) (t+k))
      rw [show k+(m+2-k)=m+2 by omega] at c
      rw [program]
      exact c

theorem execute (p : Program) (n : Nat) (h : Steps p t x w y) (l : w.length=n)
    (v : Tape) :
    let seed := Trio.tape ((program p t n).load (later n v)) x
    read seed (stamp seed (100*n))=board v y := by
  dsimp only
  rw [Fifo.exact]
  have g (u : Tape) (a : Nat) : scan 0 (Trio.tape u a)=board u a := Energy.install _ _
  rw [g]
  exact works p t n h l (deliver n v w l)

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Trio.Hold
