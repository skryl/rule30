import Rule30.BobbinLogicReturnWeightedPair

/-! A fixed pop instruction for the population of paired bit sums.
It branches on the live digit, removes its carry and reconstructs
exactly the stack of the remaining pairs, including the initial
unbounded count. No guess about the digit is needed. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Weighted.Pair
open HiddenTile.Ivy.Fifo (Word)
open Tail.Trio (Site)
set_option Elab.async false

def sum (a b : Bool) : Site := if a then if b then 2 else 1 else if b then 1 else 0
def quotient (a b : Bool) (n : Nat) := if a || b then n+2 else n+1
def repair (i : Site) := if i=0 then 4 else 3
def step : Tail.Trio.Code := fun i => ⟨⟨0,0,0⟩,repair i⟩

theorem symbol (a b : Bool) : (sum a b).val=a.toNat+b.toNat := by
  cases a <;> cases b <;> rfl

theorem expose (a b : Bool) (n : Nat) :
    bias (push a b n)=5*quotient a b n+Tail.Trio.digit (sum a b) := by
  cases a <;> cases b <;>
    simp [bias,push,low,high,quotient,sum,Tail.Trio.digit] <;> omega

theorem restore (a b : Bool) (n : Nat) :
    Tail.Factor.eval (step (sum a b)) (quotient a b n)=bias n := by
  cases a <;> cases b <;>
    simp [step,Tail.Factor.eval,Tail.Factor.value,sum,repair,quotient,bias] <;> omega

def reader (k : Site → Tape) := Tail.Trio.install step k

theorem readOne (a b : Bool) (n : Nat) (k : Site → Tape) :
    turns (Tail.Trio.board (reader k) (bias (push a b n))) 77=
      Tail.Trio.board (k (sum a b)) (bias n) := by
  have h : Tail.Trio.duration step=77 := by decide +kernel
  rw [expose,←h,reader,Tail.Trio.call,restore]

theorem pop {x y : Word} (e : x.length=y.length)
    (a b : Bool) (n : Nat) (k : Site → Tape) :
    let w := tape (a::x) (b::y) n (reader k)
    read w (stamp w (ready (a::x)+77))=Tail.Trio.board (k (sum a b)) (bias (count x y n)) := by
  dsimp only
  rw [Fifo.exact,turns.add,written (x:=a::x) (y:=b::y) (by simp [e]),count,readOne]

variable {σ : Type} (next : σ → Site → σ) (out : σ → Tape)

def program : Nat → σ → Tape
  | 0,s => out s
  | j+1,s => reader fun i => program j (next s i)

def fold : Word → Word → σ → σ
  | a::x,b::y,s => fold x y (next s (sum a b))
  | _,_,s => s

/-- The finite readout uses one instruction per supplied pair. The
three selected output programs can depend on the previous state. -/
theorem readAll {x y : Word} (e : x.length=y.length) (s : σ) (n : Nat) :
    turns (Tail.Trio.board (program next out x.length s) (bias (count x y n))) (77*x.length)=
      Tail.Trio.board (out (fold next x y s)) (bias n) := by
  induction x generalizing y s with
  | nil => cases y with
    | nil => rfl
    | cons => contradiction
  | cons a x ih =>
    cases y with
    | nil => contradiction
    | cons b y =>
      rw [List.length_cons,List.length_cons] at e
      rw [List.length_cons,program,count,fold,Nat.mul_succ,Nat.add_comm,turns.add,readOne]
      exact ih (Nat.succ.inj e) _

def elapsed (x : Word) := ready x+77*x.length

theorem recovered {x y : Word} (e : x.length=y.length) (s : σ) (n : Nat) :
    let w := tape x y n (program next out y.length s)
    read w (stamp w (elapsed x))=
      Tail.Trio.board (out (fold next x y s)) (bias n) := by
  dsimp only
  rw [Fifo.exact,elapsed,turns.add,written e,←e,readAll next out e]

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Weighted.Pair
