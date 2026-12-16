import Rule30.ForwardLoomPlaitIssue

/-! Eight live phases with an independent ninth veto. A three
advances by one, and a zero advances by four. Consequently H(3)
acts like a single three at every incoming phase. -/
namespace Rule30.ForwardLoom.Runnel
open HiddenTile.Holly (Phase data cost)
open HiddenTile.Holly.Home.Nine
open HiddenTile.Ivy.Fifo (Word)
open Bobbin.Fifo.Depth (liftOne lift)

inductive Key where
  | one | four | store | judge | idle | release
  deriving DecidableEq, Repr
abbrev Script := List Key

def ops : Key → List Nat
  | .one => [8,3,1,1,3,1]
  | .four => [20,20,4,25,1,25]
  | .store => [1,2,2,6,2,2]
  | .judge => [13,3,2,6,26,4]
  | .idle => Plait.keys .blank
  | .release => Plait.keys .release

def table : Key → List Phase
  | .one => [2,5,8,0,7,3,6,1,4]
  | .four => [7,2,1,4,3,8,6,0,5]
  | .store => [4,2,3,8,3,1,6,0,5]
  | .judge => [6,1,5,6,3,7,6,3,4]
  | .idle => Plait.images .blank
  | .release => Plait.images .release

def move (k : Key) (i : Phase) := (table k)[i.val]!
def digit (b : Bool) : Key := if b then .one else .four
def symbols (w : Word) := w.map digit
def execute (w : Script) (i : Phase) := w.foldl (fun q k => move k q) i

theorem cons (k : Key) (w : Script) (i : Phase) :
    execute (k::w) i=execute w (move k i) := rfl

theorem append (u v : Script) (i : Phase) :
    execute (u++v) i=execute v (execute u i) := List.foldl_append

theorem symbolsAppend (u v : Word) : symbols (u++v)=symbols u++symbols v := List.map_append

theorem idle (n : Nat) (i : Phase) : execute (List.replicate n .idle) i=i := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e : move .idle i=i := (show ∀x,move .idle x=x by decide) _
    rw [List.replicate_succ,cons,e,ih]

def label (q : Fin 8) : Phase := [3,0,2,8,4,7,1,5][q.val]!

theorem phase (q : Fin 8) :
    let i := label q
    move .one i=label (q+1) ∧ move .four i=label (q+4) ∧
    4*((data i).testBit 6).toNat+2*((data i).testBit 4).toNat+((data i).testBit 7).toNat=q.val := by
  decide +revert +kernel

theorem pulse (b : Bool) (i : Phase) (h : i≠6) :
    move (digit b) i≠6 ∧
    ((data i).testBit 7 ^^ (data (move (digit b) i)).testBit 7)=b := by
  decide +revert +kernel

theorem single (i : Phase) (b : Bool) : execute (symbols (liftOne b)) i=move (digit b) i := by
  decide +revert +kernel

theorem replaces (w : Word) (i : Phase) : execute (symbols (lift w)) i=execute (symbols w) i := by
  induction w generalizing i with
  | nil => rfl
  | cons b w ih =>
    rw [lift,List.flatMap_cons,←lift,symbolsAppend,append,single,ih]
    rfl

theorem veto (w : Word) : execute (symbols w) 6=6 := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    have e : move (digit b) 6=6 := by cases b <;> rfl
    change execute (digit b::symbols w) 6=6
    rw [cons,e,ih]

theorem live (w : Word) (i : Phase) (h : i≠6) : execute (symbols w) i≠6 := by
  induction w generalizing i with
  | nil => exact h
  | cons b w ih => exact ih _ (pulse b i h).1

end Rule30.ForwardLoom.Runnel
