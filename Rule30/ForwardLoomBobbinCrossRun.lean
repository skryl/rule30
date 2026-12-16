import Rule30.ForwardLoomBobbinCrossTerm

/-! Autonomous complementations of every input record until the
release sweep. The two timers and both decoder banks are shared by
all terms and are independent of the row. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Cross
open HiddenTile.Ivy.Fifo (Word line)
open Release (data rev raw change)
open Switch (Passive)
set_option Elab.async false

def update (m : Nat) (x : Pair) : Pair := (change m x.1,change m x.2)
def row (m : Nat) (xs : Row) := xs.map (update m)
def front (u : Tape) (p : Bool) := (u++[1,1]).map (rev p)
def last (p : Bool) := ([2,2,1,1,1] : Tape).map (rev p)
def card (u : Tape) (p : Bool) (xs : Row) := front u p ++ deck p xs ++ last p

def width (u : Tape) (k : Nat) := 5*(u.length+7+10*k)
def page (n m : Nat) (u : Tape) (xs : Row) :=
  Release.frame n m (card u (change (n-m) false) xs)

def seed (n : Nat) (s t : State) (xs : Row) := page n 0 (decoder.program s t) xs

theorem initial (xs : Row) : row 0 xs=xs := by
  rw [row,show update 0=id from rfl,List.map_id]

theorem deckLength (p : Bool) (xs : Row) : (deck p xs).length=10*xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [deck,List.flatMap_cons,←deck,List.length_append,ih,List.length_cons,Nat.mul_succ,
      Nat.add_comm]
    rfl

theorem length (u : Tape) (p : Bool) (xs : Row) :
    (raw (card u p xs)).length=width u xs.length := by
  rw [Release.size,card,List.length_append,List.length_append,front,List.length_map,
    List.length_append,deckLength,last,List.length_map,width]
  simp only [List.length_cons,List.length_nil]
  omega

theorem size (n : Nat) (s t : State) (xs : Row) :
    (seed n s t xs).length≤10*Circuit.Cubic.limit n+25+
      5*(decoder.bound s t+7+10*xs.length) := by
  refine Nat.le_trans (Release.sizeBound n (card (decoder.program s t) (change (n-0) false) xs)) ?_
  rw [length,width]
  have := (decoder.codeSize s t).2
  omega

theorem deckNext (p : Bool) (m : Nat) (xs : Row) :
    children (deck p (row m xs))=raw (deck (!p) (row (m+1) xs)) := by
  have a (x : Pair) :
      children (term p x)=raw (term (!p) (!x.1,!x.2)) := by
    rcases x with ⟨b,c⟩
    decide +revert +kernel
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [row,deck,List.map_cons,List.flatMap_cons,children,raw,List.flatMap_append]
    exact congr (congrArg List.append (a (update m x))) ih

theorem renew (n : Nat) (u : Tape) (xs : Row) (h : Passive u) :
    Release.Fits n (width u xs.length)
      fun m => card u (change (n-m) false) (row m xs) := by
  intro m l
  dsimp only
  constructor
  · rw [length,row,List.length_map]
  have a : Passive [1,1] := by simp [Passive]
  have b : Passive [2,2,1,1,1] := by simp [Passive]
  have g (p : Bool) :
      children (card u p (row m xs))=raw (card u (!p) (row (m+1) xs)) := by
    simp only [card,front,last,children,raw,List.flatMap_append]
    exact congr (congrArg List.append (congr (congrArg List.append (Switch.refresh _ p (h.append a)))
      (deckNext p m xs))) (Switch.refresh _ p b)
  rw [g,show n-m=n-(m+1)+1 by omega,change,Bool.not_not]

theorem generated (n m : Nat) (s t : State) (xs : Row) (h : m≤n) :
    let u := decoder.program s t
    let d := Release.date n (width u xs.length) m
    stamp (seed n s t xs) m=d ∧ phase d=0 ∧ line source (seed n s t xs) d=page n m u (row m xs) := by
  have g := Release.delivery (renew n _ xs (decoder.codeSize s t).1) m h
  rw [initial] at g
  exact g

end Rule30.ForwardLoom.Bobbin.Fifo.Cross
