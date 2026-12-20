import Rule30.BobbinLogicTailCode

/-! The entire queue is encoded by one repeated word. Each position
five times further out loses one factor of five when the head fires.
The one terminal program is independent of the width on a read.
The appendant for a write factors into a width-dependent multiplier
and a payload determined by the head. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Ages
open HiddenTile.Ivy.Fifo (Word line takeOne)
open Drift (Sends)
open Tail (value)
set_option Elab.async false
set_option maxRecDepth 12000

def data (xs : Word) := units (value xs)
def load (c : Tape) (xs : Word) : State := ⟨3,data xs ++ c⟩
def literal (c : Tape) (xs : Word) := Energy.literal 3 (load c xs).ones

theorem installed (c : Tape) (xs : Word) : scan 0 (literal c xs)=load c xs :=
  Energy.install _ _

theorem height (n : Nat) : (units n).length=6*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold units at *
    rw [Action.rep,List.length_append,ih,show unitWord.length=6 by rfl]
    omega

theorem unique {x y : Word} (h : value x=value y) : x=y := by
  induction x generalizing y with
  | nil =>
    cases y with
    | nil => rfl
    | cons b y => cases b <;> simp only [value,digit] at h <;> simp at h <;> omega
  | cons a x ih =>
    cases y with
    | nil => cases a <;> simp only [value,digit] at h <;> simp at h <;> omega
    | cons b y =>
      rw [value,value] at h
      cases a <;> cases b <;> simp [digit] at h
      · exact congrArg _ (ih (by omega))
      · omega
      · omega
      · exact congrArg _ (ih (by omega))

theorem distinct {x y : Word} {c : Tape} (e : load c x=load c y) : x=y := by
  have h := List.append_cancel_right (show data x++c=data y++c from congrArg State.ones e)
  have t := congrArg List.length h
  rw [data,data,height,height] at t
  exact unique (by omega)

theorem shrinks (b : Bool) (n : Nat) :
    Sends (X b) (units (5*n)) (X b) (units n) := by
  rw [units,Action.rep.mul]
  exact Scale.copies (bulk b) n

theorem pop (b : Bool) (xs : Word) :
    Sends (A b) (data (b::xs)) (X b) (data xs) := by
  rw [data,value,Nat.add_comm,units,Action.rep.add]
  exact (head b).join (shrinks b (value xs))

def Returns (b : Bool) (c v : Tape) := Sends (X b) c ((A b).tail++[3]) v

theorem Returns.run {c v : Tape} {b : Bool} (h : Returns b c v) (xs : Word) :
    turns (load c (b::xs)) 81=load v xs := by
  have g := (pop b xs).join h
  have t := Scale.closes (i:=A b) (p:=3) (q:=3) (a:=data (b::xs)++c)
    (by rw [g.1];rfl)
  rw [g.2,length] at t
  exact t

theorem consume (b : Bool) (xs : Word) (f : Bool → Tape) :
    turns (load (controller f) (b::xs)) 81=load (f b) xs :=
  Returns.run (adapt b f) xs

theorem binary (b : Bool) (xs : Word) (f : Bool → Tape) :
    let w := literal (controller f) (b::xs)
    Fifo.read w (stamp w 81)=load (f b) xs := by
  dsimp only
  rw [Fifo.exact,installed,consume]

def payload (n : Nat) (w : Word) (v : Tape) := units (5^n * value w) ++ v

theorem tail (xs w : Word) (v : Tape) :
    load (payload xs.length w v) xs=load v (xs++w) := by
  simp only [load,payload,data,Tail.append,units,Action.rep.add,List.append_assoc]

theorem append (b : Bool) (xs : Word) (w : Bool → Word) (f : Bool → Tape) :
    turns (load (controller (fun d => payload xs.length (w d) (f d))) (b::xs)) 81=
      load (f b) (xs++w b) := by
  rw [consume,tail]

def program (n : Nat) (w : Word) (f : Bool → Tape) :=
  controller (fun d => payload n (if d then w else []) (f d))

theorem instruction (b : Bool) (xs w : Word) (f : Bool → Tape) :
    turns (load (program xs.length w f) (b::xs)) 81=load (f b) (takeOne w (b::xs)) := by
  rw [program,consume,tail,takeOne]
  cases b <;> simp

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Ages
