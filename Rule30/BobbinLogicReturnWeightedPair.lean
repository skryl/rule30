import Rule30.BobbinLogicReturnWeightedScale

/-! Store the pointwise sums of two independent streams. Each side
supplies half of a forty-sweep multiplier. Both sides write to the
same unbounded population. The right side also holds the eventual
reader, whose first instruction is independent of the input length. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Weighted.Pair
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

def low (a : Bool) := if a then 3 else 0
def high (b : Bool) := if b then 6 else 3
def push (a b : Bool) (n : Nat) := 5*n+low a+high b
def aSide (a : Bool) (u : Tape) := timesL (u++Reel.ticks 0 (low a))
def bSide (b : Bool) (v : Tape) := timesR (high b) v

theorem write (a b : Bool) (u v : Tape) (n : Nat) :
    turns (state (aSide a u) n (bSide b v)) 40=state u (push a b n) v := by
  rw [aSide,bSide,transform,state,state,push,mid,mid]
  rw [show 5*n+low a+high b=low a+(5*n+high b) by omega,Reel.ticks_add 0 (low a)]
  simp [List.append_assoc]

/-- The tail is written first, so each head will be read first. -/
def west : Word → Tape → Tape
  | [],u => u
  | a::x,u => west x (aSide a u)

def east : Word → Tape → Tape
  | [],v => v
  | b::y,v => east y (bSide b v)

def count : Word → Word → Nat → Nat
  | a::x,b::y,n => push a b (count x y n)
  | _,_,n => n

theorem store {x y : Word} (e : x.length=y.length) (u v : Tape) (n : Nat) :
    turns (state (west x u) n (east y v)) (40*x.length)=state u (count x y n) v := by
  induction x generalizing y u v with
  | nil => cases y with
    | nil => rfl
    | cons => contradiction
  | cons a x ih =>
    cases y with
    | nil => contradiction
    | cons b y =>
      rw [List.length_cons,List.length_cons] at e
      rw [west,east,List.length_cons,Nat.mul_succ,turns.add,ih (Nat.succ.inj e),write,count]

def bias (n : Nat) := n+5
def front (x : Word) := (west x []).flatMap Gate.slot
def back (y : Word) (c : Tape) :=
  Energy.literal 2 (east y (Reel.ticks 0 5++receive c))

def tape (x y : Word) (n : Nat) (c : Tape) := front x ++ bank n ++ back y c
def ready (x : Word) := 40*x.length+19

theorem install (x y : Word) (n : Nat) (c : Tape) :
    scan 0 (tape x y n c)=state (west x []) n (east y (Reel.ticks 0 5++receive c)) := by
  have e : tape x y n c=Energy.literal 2
      (mid (west x []) 0 n (east y (Reel.ticks 0 5++receive c))) := by
    simp only [tape,front,back,bank,Energy.literal,mid,List.flatMap_append,List.append_assoc]
  rw [e,Energy.install];rfl

theorem written {x y : Word} (e : x.length=y.length) (n : Nat) (c : Tape) :
    turns (scan 0 (tape x y n c)) (ready x)=Tail.Trio.board c (bias (count x y n)) := by
  rw [install,ready,turns.add,store e]
  have g := Weighted.convert (bias (count x y n)) c
  simpa only [bias,state,mid,Reel.ticks_add,List.append_assoc] using g

theorem raw {x y : Word} (e : x.length=y.length) (n : Nat) (c : Tape) :
    let w := tape x y n c
    read w (stamp w (ready x))=Tail.Trio.board c (bias (count x y n)) := by
  dsimp only
  rw [Fifo.exact,written e]

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Weighted.Pair
