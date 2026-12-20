import Rule30.BobbinLogicReturnWeightedLock

/-! One autonomous pass over arbitrary independently loaded words.
The right operand supplies one natural weight per bit. At equality
a single final sweep inserts their sum plus the initial count
between any two chosen words, at any chosen write cursor. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Weighted
open HiddenTile.Ivy.Fifo (Word)
open Tail.Mirror (order)
open Reel (ticks)
set_option Elab.async false

abbrev Data := List (Bool × Nat)
def keys (y : Data) : Word := y.map Prod.fst
def cost (y : Data) := (y.map Prod.snd).sum

def westTape : Word → Tape → Tape
  | [],u => left false u
  | a::x,u => left true (left a (westTape x u))

def eastTape : Data → Tape → Tape
  | [],v => right false 0 v
  | (b,m)::y,v => right true 0 (right b m (eastTape y v))

def start (x : Word) (y : Data) (u : Tape) (n : Nat) (v : Tape) :=
  state (westTape x u) n (eastTape y v)

def delay : Word → Word → Nat
  | [],[] => 4
  | [],_::_ => 2
  | _::_,[] => 3
  | a::x,b::y => if a=b then 8+delay x y else if a then 7 else 6

def outcome (s target : State) : Ordering → Prop
  | .eq => s=target
  | .lt => Locked 0 s
  | .gt => Locked 4 s

theorem execute (x : Word) (y : Data) (u : Tape) (n : Nat) (v : Tape) :
    outcome (turns (start x y u n v) (delay x (keys y))) (state u (n+cost y) v)
      (order x (keys y)) := by
  induction x generalizing y n with
  | nil =>
    cases y with
    | nil => exact add false u v n 0
    | cons z y =>
      cases z with
      | mk b m => exact smaller u (right b m (eastTape y v)) n 0
  | cons a x ih =>
    cases y with
    | nil => exact larger (left a (westTape x u)) v n 0
    | cons z y =>
      rcases z with ⟨b,m⟩
      have d : keys ((b,m)::y)=b::keys y := rfl
      have c : cost ((b,m)::y)=m+cost y := rfl
      rw [start,westTape,eastTape,c,d,delay]
      by_cases g : a=b
      · subst b
        rw [if_pos rfl,show 8=4+4 by rfl,turns.add,turns.add,add,Nat.add_zero,
          add,←Nat.add_assoc]
        cases a <;> exact ih y (n+m)
      rw [if_neg g]
      cases a <;> cases b
      · contradiction
      · change outcome (turns _ (4+2)) _ .lt
        rw [turns.add,add,Nat.add_zero]
        exact smaller _ _ _ _
      · change outcome (turns _ (4+3)) _ .gt
        rw [turns.add,add,Nat.add_zero]
        exact larger _ _ _ _
      contradiction

theorem matched {x : Word} {y : Data} (h : x=keys y) (u : Tape) (n : Nat) (v : Tape) :
    turns (start x y u n v) (delay x (keys y))=state u (n+cost y) v := by
  have a := execute x y u n v
  rw [(Tail.Mirror.sameOrder _ _).mpr h] at a
  exact a

def head (u : Tape) : Tape := [3,3,3] ++ Compare.place u 0
def last (q : Digit) (v : Tape) := Compare.place v 0 ++ List.replicate q.val 3
def enter (x : Word) (y : Data) (u : Tape) (n : Nat) (v : Tape) (q : Digit) :=
  start x y (head u) n (last q v)

theorem load (u : Tape) (n : Nat) (v : Tape) (q : Digit) :
    turn (state (head u) n (last q v))=⟨q,mid u 0 n v⟩ := by
  have a : send 2 (head u)=⟨0,u⟩ := by
    rw [head,send.append,show send 2 [3,3,3]=⟨0,[]⟩ by rfl]
    exact Compare.generate u 0
  have b : send 0 (last q v)=⟨q,v⟩ := by
    rw [last,send.append,Compare.generate]
    have e := (show ∀q : Digit,send 0 (List.replicate q.val 3)=⟨q,[]⟩ by decide +kernel) q
    change pre v (send 0 _)=_
    rw [e]
    simp [pre]
  have d := Reel.copies (s:=[0]) (x:=0) (y:=0) ⟨rfl,rfl⟩ n
  exact stroke (((Drift.Sends.row a).join d).join (Drift.Sends.row b))

theorem deliver {x : Word} {y : Data} (h : x=keys y)
    (u : Tape) (n : Nat) (v : Tape) (q : Digit) :
    turns (enter x y u n v q) (delay x (keys y)+1)=⟨q,mid u 0 (n+cost y) v⟩ := by
  rw [turns,enter,matched h,load]

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Weighted
