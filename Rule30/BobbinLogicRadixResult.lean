import Rule30.BobbinLogicRadixSix
import Rule30.BobbinLogicRadixChain
import Rule30.BobbinLogicEnergyResult

/-! All statements here run the literal original binary source.
A stamp counts commands elapsed, so two different multiplicities
are compared at equal sweep index and may have different dates. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Radix
open HiddenTile.Ivy.Fifo (Word line)
open Action (rep)
open Branch (rank)
set_option Elab.async false

def tape (x : Register) (n : Nat) : Word :=
  Energy.literal x.write (input x n).ones

theorem install (x : Register) (n : Nat) : scan 0 (tape x n)=input x n :=
  Energy.install ..

theorem raw (x : Register) (n t : Nat) :
    read (tape x n) (stamp (tape x n) t)=turns (input x n) t := by
  rw [Fifo.exact,install]

theorem verdict (x : Register) (n : Nat) :
    (∃t,line source (tape x n) t=[]) ↔ drains (input x n) := by
  rw [Fifo.halt,install]

theorem repeatLength (w : Tape) (n : Nat) : (rep w n).length=w.length*n := by
  induction n with
  | zero => rfl
  | succ k ih => rw [rep,List.length_append,ih,Nat.mul_succ,Nat.add_comm]

theorem size (x : Register) (n : Nat) :
    (tape x n).length=5*(x.left.length+x.block.length*n+x.right.length)+x.write.val := by
  simp only [tape,Energy.size,input,List.length_append,repeatLength]

theorem repeatChildren (w : Tape) (n : Nat) :
    children (rep w n)=(List.replicate n (children w)).flatten := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [rep,List.replicate_succ,List.flatten_cons,←ih]
    exact List.flatMap_append

theorem affineRaw (x : Register) (t d : Nat) :
    ∃y : Register,∀n,let w := tape x (d+5^rank t*n)
      read w (stamp w t)=input y n ∧
      line source w (stamp w (t+1))=children y.left ++
        (List.replicate n (children y.block)).flatten ++ children y.right := by
  obtain ⟨y,h⟩ := affine x t d
  refine ⟨y,?_⟩
  intro n
  dsimp only
  rw [stamp,produced,raw,h]
  refine ⟨rfl,?_⟩
  rw [←repeatChildren]
  simp only [input,children,List.flatMap_append]

def cursor (x : Register) (n t : Nat) :=
  (read (tape x n) (stamp (tape x n) t)).write

theorem readout (T : Nat) :
    ∃w : Tape,∀p a b t d m n,t<T →
      let x : Register := ⟨p,a,w,b⟩
      cursor x (d+5^rank t*m) (t+1)=cursor x (d+5^rank t*n) (t+1)
        ↔ t%3=2 ∨ m%5=n%5 := by
  obtain ⟨w,h⟩ := saturated T
  refine ⟨w,?_⟩
  intro p a b t d m n l
  dsimp only [cursor]
  rw [raw,raw]
  exact regular (x:=⟨p,a,w,b⟩) h l d m n

theorem six (p : Digit) (a b : Tape) (m n : Nat) :
    let x : Register := ⟨p,a,[1,1,2,2,4,3],b⟩
    (∀i,i≤5 → cursor x (n+m) i=cursor x n i) ↔ 625∣m := by
  simp only [cursor,raw]
  exact fourDigits p a b m n

end Rule30.ForwardLoom.Bobbin.Fifo.Radix
