import Rule30.ForwardLoomBobbinLogic

/-! Forget the zero runs in a Bobbin tape. Each one keeps its absolute
position modulo five. The only further datum is the next write position
modulo five. The reduction includes the zero-only final sweep. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo
open HiddenTile.Ivy.Fifo (Word line table takeOne tick)
abbrev Digit := Fin 5
abbrev Tape := List Digit

structure State where
  write : Digit
  ones : Tape
deriving DecidableEq, Repr

def pre (xs : Tape) (s : State) := State.mk s.write (xs++s.ones)

theorem pre.nil (s : State) : pre [] s=s := rfl
theorem pre.assoc (a b : Tape) (s : State) : pre (a++b) s=pre a (pre b s) := by
  simp [pre,List.append_assoc]

def scan (c : Digit) : Word → State
  | [] => ⟨c,[]⟩
  | b::w => pre (if b then [c] else []) (scan (c+1) w)

theorem scan.append (c : Digit) (x y : Word) :
    scan c (x++y)=pre (scan c x).ones (scan (scan c x).write y) := by
  induction x generalizing c with
  | nil => rfl
  | cons b x ih =>
    rw [List.cons_append,scan,scan,ih]
    exact (pre.assoc _ _ _).symm

def birth (r : Digit) : Word := [P,Y,X,[false],Z][r.val]!
def children (xs : Tape) := xs.flatMap birth

def send (q : Digit) (xs : Tape) := scan q (children xs)
def turn (s : State) := send s.write s.ones

def next (q r : Digit) : Digit := if r=3 then q+1 else q
def put (q r : Digit) : Tape :=
  match r.val with
  | 0 => [q]
  | 1 => [q+2]
  | 2 => [q+1]
  | 3 => []
  | _ => [q+2,q+3]

theorem send.nil (q : Digit) : send q []=⟨q,[]⟩ := rfl

theorem one (q r : Digit) : scan q (birth r)=⟨next q r,put q r⟩ := by
  decide +revert

theorem send.cons (q r : Digit) (xs : Tape) :
    send q (r::xs)=pre (put q r) (send (next q r) xs) := by
  rw [send,children,List.flatMap_cons,scan.append,one]
  rfl

theorem send.append (q : Digit) (a b : Tape) :
    send q (a++b)=pre (send q a).ones (send (send q a).write b) := by
  unfold send children
  rw [List.flatMap_append,scan.append]

def phase (n : Nat) : Digit := ⟨n%5,by omega⟩

theorem phase.add (t : Nat) : phase (t+1)=phase t+1 := by
  exact Fin.ext (Nat.mod_add_mod _ _ _).symm

theorem scan.write (t : Nat) (w : Word) :
    (scan (phase t) w).write=phase (t+w.length) := by
  induction w generalizing t with
  | nil => rfl
  | cons b w ih =>
    rw [scan,List.length_cons,←phase.add,show t+(w.length+1)=t+1+w.length by omega]
    exact ih _

theorem sweep {t : Nat} {w x y : Word} (h : line source w t=x++y) :
    line source w (t+x.length)=y++children (scan (phase t) x).ones := by
  induction x generalizing y t with
  | nil => simpa [scan,children] using h
  | cons b x ih =>
    rw [List.length_cons,show t+(x.length+1)=t+1+x.length by omega,scan,←phase.add]
    have c : line source w (t+1)=x++(if b then y++birth (phase t) else y) := by
      rw [tick,h,show table source t=birth (phase t) from rfl]
      cases b <;> simp [takeOne,List.append_assoc]
    rw [ih c]
    cases b <;> simp [pre,children,List.append_assoc]

def read (w : Word) (t : Nat) := scan (phase t) (line source w t)

theorem produced (w : Word) (t : Nat) :
    line source w (t+(line source w t).length)=children (read w t).ones := by
  exact sweep (y:=[]) (List.append_nil _).symm

theorem generation (w : Word) (t : Nat) :
    read w (t+(line source w t).length)=turn (read w t) := by
  rw [read,produced,turn,send,read,scan.write]

def stamp (w : Word) : Nat → Nat
  | 0 => 0
  | n+1 => stamp w n+(line source w (stamp w n)).length

def turns (s : State) : Nat → State
  | 0 => s
  | n+1 => turn (turns s n)

theorem turns.add (s : State) (k n : Nat) :
    turns s (k+n)=turns (turns s k) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.add_succ,turns,ih,turns]

theorem exact (w : Word) (n : Nat) :
    read w (stamp w n)=turns (scan 0 w) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [stamp,generation,ih,turns]

def drains (s : State) := ∃n,(turns s n).ones=[]

theorem halt (w : Word) :
    (∃t,line source w t=[]) ↔ drains (scan 0 w) := by
  constructor
  · rintro ⟨t,h⟩
    apply Classical.byContradiction
    intro no
    have live (i : Nat) : line source w (stamp w i)≠[] := by
      intro a
      apply no
      refine ⟨i,?_⟩
      rw [←exact,read,a]
      rfl
    have bound (i : Nat) : i≤stamp w i := by
      induction i with
      | zero => exact Nat.zero_le _
      | succ i ih =>
        rw [stamp]
        have e := List.length_pos_iff.mpr (live i)
        omega
    have u := blank w t (stamp w t-t) h
    rw [Nat.add_sub_of_le (bound t)] at u
    exact live t u
  rintro ⟨n,h⟩
  refine ⟨stamp w n+(line source w (stamp w n)).length,?_⟩
  have e := produced w (stamp w n)
  rw [exact,h] at e
  exact e

end Rule30.ForwardLoom.Bobbin.Fifo
