import Rule30.ForwardLoomBobbinChainLaunch

/-! Clear the unique high of the NAND daughter at creation.
No other bit is changed. Continue every subsequent command at its
ordinary phase. Each of the four edited histories survives forever. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Chain
open HiddenTile.Ivy.Fifo (Word line tick table takeOne)
open Action (value write)

def aligned (t : Nat) (w : Word) := zeros (t%5)++w
def restart (t : Nat) (w : Word) (k : Nat) :=
  line source (aligned t w) (t%5+k)

theorem resume (t : Nat) (w : Word) : restart t w 0=w := by
  let a := t%5
  have e := sweep (w:=aligned t w) (x:=zeros a) (y:=w) (t:=0) rfl
  have b : (scan (phase 0) (zeros a)).ones=[] := by
    have f := skip a 0 []
    rw [List.append_nil] at f
    rw [f];rfl
  rw [b,zeros,copies.length,List.length_singleton,Nat.one_mul,Nat.zero_add,show children []=[] from rfl,
      List.append_nil] at e
  exact e

theorem resumeTick (t k : Nat) (w : Word) :
    restart t w (k+1)=takeOne (table source (t+k)) (restart t w k) := by
  have e : table source (t%5+k)=table source (t+k) :=
    congrArg birth (show phase (t%5+k)=phase (t+k) from Fin.ext (Nat.mod_add_mod _ _ _))
  rw [restart,restart,←Nat.add_assoc,tick,e]

def switchTime (x y : Bool) := third x y+1
def damaged (x y : Bool) := (row x y 5).tail++O
def altered (x y : Bool) (k : Nat) :=
  if k<switchTime x y then line source (tape x y) k
  else restart (switchTime x y) (damaged x y) (k-switchTime x y)

def high (x y : Bool) := (row x y 5).tail.length+(if both x y then 2 else 0)

variable (x y : Bool)

theorem one :
    let t := switchTime x y
    let j := high x y
    let w := line source (tape x y) t
    (∀i<t,altered x y i=line source (tape x y) i) ∧
    w[j]?=some true ∧ altered x y t=w.set j false := by
  dsimp only
  have f (u : Word) (b : Bool) :
      (u++write b)[u.length+(if b then 2 else 0)]?=some true ∧
      (u++write b).set (u.length+(if b then 2 else 0)) false=u++O := by
    induction u with
    | nil => cases b <;> exact ⟨rfl,rfl⟩
    | cons a u ih =>
      rw [List.cons_append,List.length_cons,Nat.succ_add,List.getElem?_cons_succ,
          List.set_cons_succ,ih.1,ih.2]
      exact ⟨rfl,rfl⟩
  refine ⟨fun _ l=>if_pos l,?_⟩
  rw [altered,if_neg (by omega),Nat.sub_self,resume,switchTime,
      (witness x y).2.2.live.2.2,high]
  exact ⟨(f _ _).1,(f _ _).2.symm⟩

theorem follows (k : Nat) (l : switchTime x y≤k) :
    altered x y (k+1)=takeOne (table source k) (altered x y k) := by
  rw [altered,altered,if_neg (by omega),if_neg (by omega),
    show k+1-switchTime x y=k-switchTime x y+1 by omega,resumeTick,Nat.add_sub_of_le l]

def depth (x y : Bool) : Nat := if x then (if y then 27 else 21) else (if y then 3 else 4)

theorem lock : Safe (advance (scan 0 (aligned (switchTime x y) (damaged x y))) (depth x y)) :=
  by cases x <;> cases y <;> decide +kernel

theorem never (k : Nat) : altered x y k≠[] := by
  rw [altered]
  split
  · rw [ne_eq,exhaust]
    cases x <;> cases y <;> simp [switchTime,third] at * <;> omega
  intro h
  exact eternal (lock x y) ((halt _).mp ⟨_,h⟩)

end Rule30.ForwardLoom.Bobbin.Fifo.Chain
