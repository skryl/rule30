import Rule30.BobbinLogicReturnCallsBase25Gate

/-! A single program for every width. Its two possible signals merge
to exactly the same data format before the common return. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Base25
open Action (rep)
open Drift (Sends)
open HiddenTile.Ivy.Fifo (Word takeOne)
set_option Elab.async false
set_option maxRecDepth 18000

def value : Word → Nat
  | [] => 0
  | b::xs => 25*value xs + digit b

def load (c : Tape) (xs : Word) : State := ⟨1,rep block (value xs)++c⟩
def pause (c : Tape) (xs : Word) : State := ⟨0,rep merged (value xs)++c⟩
def literal (c : Tape) (xs : Word) := Energy.literal 1 (load c xs).ones

theorem distinct {xs ys : Word} (e : value xs=value ys) : xs=ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons b ys => cases b <;> simp [value,digit] at e <;> omega
  | cons a xs ih =>
    cases ys with
    | nil => cases a <;> simp [value,digit] at e <;> omega
    | cons b ys =>
      rw [value,value] at e
      cases a <;> cases b <;> simp [digit] at e
      · exact congrArg _ (ih (by omega))
      · omega
      · omega
      · exact congrArg _ (ih (by omega))

variable {c v : Tape} {b : Bool}

theorem merge (h : Sends (active b) c ((initial b).tail++[0]) v) (xs : Word) :
    turns (load c (b::xs)) 24=pause v xs := by
  have g := (pop b (value xs)).join h
  have k := Scale.closes (i:=initial b) (p:=1) (q:=0)
    (a:=rep block (25*value xs + digit b)++c)
    (by rw [g.1];cases b <;> rfl)
  rw [g.2,show (initial b).length=24 by cases b <;> rfl] at k
  exact k

theorem returnStep (h : Sends restore c (restore.tail++[1]) v) (xs : Word) :
    turns (pause c xs) 21=load v xs := by
  have g : Sends restore (rep merged (value xs)) restore (rep block (value xs)) :=
    Scale.copies back (value xs)
  have f := g.join h
  have k := Scale.closes (i:=restore) (p:=0) (q:=1) (a:=rep merged (value xs)++c)
    (by rw [f.1];rfl)
  rw [f.2] at k
  exact k

theorem advance (h : Sends (active b++restore) c ((initial b++restore).tail++[1]) v)
    (xs : Word) : turns (load c (b::xs)) 45=load v xs := by
  have g := (bulk b (value xs)).join h
  have k := Scale.closes (i:=initial b++restore) (p:=1) (q:=1)
    (a:=rep block (25*value xs + digit b)++c)
    (by rw [g.1];cases b <;> rfl)
  rw [g.2,show (initial b++restore).length=45 by cases b <;> rfl] at k
  exact k

theorem consume (f : Bool → Tape) (b : Bool) (xs : Word) :
    turns (load (install f) (b::xs)) 45=load (f b) xs :=
  advance (dispatch b f) xs

theorem binary (f : Bool → Tape) (b : Bool) (xs : Word) :
    let w := literal (install f) (b::xs)
    Fifo.read w (stamp w 24)=pause (resume (f b)) xs ∧
    Fifo.read w (stamp w 45)=load (f b) xs := by
  dsimp only
  rw [Fifo.exact,Fifo.exact]
  have g : scan 0 (literal (install f) (b::xs))=load (install f) (b::xs) :=
    Energy.install _ _
  rw [g]
  exact ⟨merge (stage b (fun d => resume (f d))) xs,consume f b xs⟩

theorem appendValue (xs ys : Word) :
    value (xs++ys)=value xs+25^xs.length*value ys := by
  induction xs with
  | nil => simp [value]
  | cons b xs ih =>
    rw [List.cons_append,value,value,List.length_cons,Nat.pow_succ,ih,
      Nat.mul_add,Nat.mul_comm (25^xs.length) 25,Nat.mul_assoc]
    omega

def program (n : Nat) (w : Word) (f : Bool → Tape) :=
  install (fun b => rep block (25^n*value (if b then w else []))++f b)

theorem instruction (b : Bool) (xs w : Word) (f : Bool → Tape) :
    turns (load (program xs.length w f) (b::xs)) 45=load (f b) (takeOne w (b::xs)) := by
  rw [program,consume,load,load,takeOne]
  cases b <;> simp [appendValue,value,rep,Action.rep.add,List.append_assoc]

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Base25
