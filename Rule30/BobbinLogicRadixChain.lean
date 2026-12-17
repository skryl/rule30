import Rule30.BobbinLogicRadixAffine

/-! A single coherent chain, conditional on a multiplicity test that
escapes all eventual periods which are powers of five. No infinitary
input is used by the source. Each node concerns only finite tapes. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Radix
open Branch (rank)
set_option Elab.async false

structure Node (x : Register) where
  digits : Tape
  date : Nat
  residual : Register
  valid : Trace x digits date residual
  undecided : ¬FiniteTest residual

namespace Node

variable {x : Register}

def Succ (u v : Node x) :=
  ∃k d,Fires u.residual k ∧ v.digits=u.digits++[d] ∧
    v.date=u.date+(k+1) ∧ v.residual=branch (orbit u.residual k) d

theorem next (u : Node x) : ∃v,Succ u v := by
  obtain ⟨k,d,h,n⟩ := continueReading u.undecided
  have g := u.valid.append (Trace.more d h (Trace.done _))
  exact ⟨⟨_,_,_,g,n⟩,k,d,h,rfl,rfl,rfl⟩

theorem nested (h : ¬FiniteTest x) :
    ∃f : Nat → Node x,(f 0).date=0 ∧ (f 0).residual=x ∧
      (∀k,Succ (f k) (f (k+1))) ∧
      (∀k,(f k).digits.length=k ∧ k≤rank (f k).date) := by
  let u : Node x := ⟨[],0,x,Trace.done _,h⟩
  let f (k : Nat) := Nat.rec (motive:=fun _ => Node x) u
    (fun _ v => Classical.choose v.next) k
  have g : ∀k,Succ (f k) (f (k+1)) := fun k => Classical.choose_spec (f k).next
  refine ⟨f,rfl,rfl,g,?_⟩
  have l : ∀k,(f k).digits.length=k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      obtain ⟨_,_,_,a,_⟩ := g k
      rw [a,List.length_append,ih]
      rfl
  intro k
  exact ⟨l k,Nat.le_trans (Nat.le_of_eq (l k).symm) (f k).valid.capacity⟩

end Node
end Rule30.ForwardLoom.Bobbin.Fifo.Radix
