import Rule30.BobbinLogicReturnPressureShortGate

/-! A single pair of finite control words pops either digit and
appends the selected word to the pending stack. On the empty branch
the same pair transfers the pending stack back to the front, or can
be prepared to clear the source if both stacks are empty. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Pressure.Short
open HiddenTile.Ivy.Fifo (Word)
open Tail (Program)
set_option Elab.async false
set_option maxRecDepth 16000

def number : Word → Nat
  | [] => 0
  | b::w => 5*number w+digit b

theorem unique (a b : Word) (h : number a=number b) : a=b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons d v => cases d <;> simp [number,digit] at h
  | cons c u ih =>
    cases b with
    | nil => cases c <;> simp [number,digit] at h
    | cons d v =>
      have m : c=d := by
        cases c <;> cases d <;> simp [number,digit] at h ⊢ <;> omega
      subst d
      rw [number,number] at h
      exact congrArg (List.cons c) (ih v (by omega))

theorem append (x y : Word) :
    number (x++y)=number x+5^x.length*number y := by
  induction x with
  | nil => simp [number]
  | cons b x ih =>
    rw [List.cons_append,number,number,ih,List.length_cons,Nat.pow_succ,
      Nat.mul_add,Nat.mul_comm (5^x.length) 5,Nat.mul_assoc]
    omega

def board (c : Program) (x y : Word) :=
  loaded c (number x) (number y.reverse)

def width (w : Bool → Word) (m : Mode) := (w (m.getD false)).length

def result (w : Bool → Word) (f : Bool → Program) (v : Tape) : Mode → Program
  | none => ⟨[],v⟩
  | some b => ⟨(f b).middle ++ Reel.ticks 2 (number (w b).reverse), (f b).last⟩

def cost (w : Bool → Word) :=
  (37*max (w false).length (w true).length + 1 - 28)/2

def time (w : Bool → Word) := 41+2*cost w

theorem one (w : Bool → Word) (h : max (w false).length (w true).length=1) :
    time w=51 := by rw [time,cost,h]

def plan (w : Bool → Word) (f : Bool → Program) (v : Tape) :=
  compile (cost w) (width w) (result w f v)

variable (w : Bool → Word) (f : Bool → Program) (v : Tape)

theorem prepared : Works (cost w) (width w) (plan w f v) (result w f v) := by
  apply ready
  intro m
  cases m with
  | none => change 37*(w false).length≤_; unfold cost; omega
  | some b =>
    change 37*(w b).length≤_
    cases b <;> unfold cost <;> omega

theorem consume (b : Bool) (x y : Word) :
    turns (board (plan w f v) (b::x) y) (time w) =
      board (f b) x (y++w b) := by
  rw [board,board,List.reverse_append,append,List.length_reverse]
  have z := run (prepared w f v) (some b) (number x) (number y.reverse)
  simpa only [loaded,number,time,count,result,width,spare,Option.getD_some,Option.isSome_some,
    if_true,Reel.ticks_add,List.append_assoc] using z

theorem flip (target : Program) (y : Word) :
    turns (board (plan w f (target.middle++target.last)) [] y) (time w) =
      board target y.reverse [] := by
  have z := run (prepared w f (target.middle++target.last)) none 0 (number y.reverse)
  simpa only [board,loaded,time,count,result,spare,Option.isSome_none,Bool.false_eq_true,
    if_false,show Reel.ticks 2 (number [].reverse)=[] by rfl,List.append_assoc,List.nil_append,
    show number []=0 by rfl,show Action.rep unit 0=[] by rfl,show Reel.ticks 2 0=[] by rfl] using z

theorem stop :
    turns (board (plan w f []) [] []) (time w) = ⟨3,[]⟩ :=
  run (prepared w f []) none 0 0

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Pressure.Short
