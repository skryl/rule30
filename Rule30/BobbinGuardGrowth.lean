import Rule30.BobbinBoardResult

/-! On every negative X installation, arbitrarily late high commands
of phase one write Y while the residual queue is arbitrarily long.
Its end stays at residue four. -/
namespace Rule30.ForwardLoom.Bobbin.Guard
open Fifo
open HiddenTile.Ivy.Fifo (Word line tick takeOne table)
open Fifo.Lace (Pairs)
open Fifo.Lace.Return (input)
set_option Elab.async false
set_option maxRecDepth 12000

def Width (u : Pairs) (j : Nat) := (line source (input u) j).length
def Window (u : Pairs) (j : Nat) :=
  phase j=1 ∧ phase (j+Width u j)=4 ∧
    (∃ x,line source (input u) j=true::x ∧ line source (input u) (j+1)=x++Y) ∧
    ∃ xs,(Fifo.read (input u) j).ones=xs++[4]

variable {u : Pairs} {j t : Nat} {w v : Word} {r : Digit} {rs : Tape}

theorem unpad (z : line source w t=v) (o : (Fifo.read w t).ones=r::rs) :
    ∃ j,t≤j ∧ phase j=r ∧ Fifo.read w j=Fifo.read w t ∧ ∃ x,line source w j=true::x := by
  induction v generalizing t with
  | nil => rw [Fifo.read,z] at o;contradiction
  | cons b v ih =>
    cases b
    · have a : line source w (t+1)=v := by rw [tick,z];rfl
      have e : Fifo.read w (t+1)=Fifo.read w t := by rw [Fifo.read,a,Fifo.read,z,phase.add];rfl
      obtain ⟨j,l,p,s,y⟩ := ih a (by rw [e,o])
      exact ⟨j,by omega,p,s.trans e,y⟩
    rw [Fifo.read,z] at o
    change phase t::_=r::rs at o
    exact ⟨t,Nat.le_refl _,(List.cons.inj o).1,rfl,v,z⟩

theorem later (h : ¬Lace.same u) (n : Nat) : n≤stamp (input u) n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have a := List.length_pos_iff.mpr
      (Lace.Return.quietGrowth u h (stamp (input u) n)).2.1
    rw [stamp]
    omega

theorem finalLetter (r k : Nat) :
    ∃ xs,Lace.Return.bank (Lace.Return.first r) (k+1)=xs++[4] := by
  induction k with
  | zero =>
    refine ⟨Lace.Return.ones r++([0]++Lace.Return.ones r),?_⟩
    simp [Lace.Return.bank,Lace.Return.first,Lace.Return.ribs,List.append_assoc]
  | succ k ih =>
    obtain ⟨xs,e⟩ := ih
    exact ⟨Lace.Return.first r++xs,by rw [Lace.Return.bank,e,List.append_assoc]⟩

theorem growth (h : ¬Lace.same u) (N : Nat) :
    ∃ j,N<j ∧ N<Width u j ∧ Window u j := by
  let i := 5+3*(N+1)
  let t := stamp (input u) i
  have e : Fifo.read (input u) t=⟨4,Lace.Return.bank (Lace.Return.first (N+1))
      (5*Lace.Mark.errors u)⟩ := by
    rw [show t=stamp (input u) (5+3*(N+1)) from rfl,Fifo.exact,turns.add,
      Lace.Return.five,Lace.Return.stages]
  have g := mt (Lace.Mark.bound u).2.mp h
  have p : 0<5*Lace.Mark.errors u := by omega
  obtain ⟨rs,b⟩ : ∃ rs,(Fifo.read (input u) t).ones=1::rs := by
    rw [e,show 5*Lace.Mark.errors u=Nat.succ (5*Lace.Mark.errors u-1) by omega,
      Lace.Return.bank,Lace.Return.first,Lace.Return.ribs,Lace.Return.ones,
      List.replicate_succ]
    exact ⟨_,rfl⟩
  obtain ⟨j,l,q,f,x,z⟩ := unpad rfl b
  have m : N<t := by
    have a : 5+3*(N+1)≤t := later h i
    omega
  have a : N<(Fifo.read (input u) j).ones.length := by
    rw [f,e]
    change N<(Lace.Return.bank _ _).length
    rw [Lace.Return.bankSize]
    have := Nat.le_mul_of_pos_right (2*(N+1)+2) p
    omega
  refine ⟨j,by omega,Nat.lt_of_lt_of_le a (BoardTail.noMore ..),q,?_,⟨x,z,?_⟩,?_⟩
  · rw [Width,←scan.write,←Fifo.read,f,e]
  · rw [tick,z,show table source j=birth (phase j) from rfl,q]
    rfl
  rw [f,e,show 5*Lace.Mark.errors u=Nat.succ (5*Lace.Mark.errors u-1) by omega]
  exact finalLetter _ _

theorem expansion (h : Window u j) : Width u j+4=Width u (j+1) := by
  obtain ⟨x,a,b⟩ := h.2.2.1
  rw [Width,Width,a,b,List.length_cons,List.length_append,show Y.length=5 from rfl]

end Rule30.ForwardLoom.Bobbin.Guard
