import Rule30.CopperGuardFieldHead

/-!
Initial ages, calculated using only the raw X/Y records.
Appending a field of records shifts its increment by five
binary places per earlier record.
-/
namespace Rule30.Copper.GuardField
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word line tick)
open ForwardLoom.Bobbin (source X Y copies)
open ForwardLoom.Bobbin.Fifo
open Queue.Flare.Focus.Path (state live)
open Queue.Binary (age body)
open GuardBobbin (Q zeros blocks five)

open ForwardLoom.Bobbin.Logic (bit)
open Queue.Binary (appended)
open GuardBobbin (renderLength origin)

def digits (w : Word) := w.flatMap bit
def inc (w : Word) := 2*(body (digits w)-body (digits (zeros w.length)))

theorem size (w : Word) : (digits w).length=5*w.length := renderLength _

theorem order (w : Word) :
    body (digits (zeros w.length))≤body (digits w) ∧
    (body (digits (zeros w.length))=body (digits w) ↔ true∉w) := by
  induction w with
  | nil => exact ⟨Nat.le_refl _,iff_of_true rfl (by simp)⟩
  | cons b w ih =>
    rw [List.length_cons,show zeros (w.length+1)=false::zeros w.length
      from List.replicate_succ,digits,digits,List.flatMap_cons,List.flatMap_cons,
      ←digits,←digits,appended,appended,show (bit false).length=5 from rfl,
      show (bit b).length=5 by cases b <;> rfl]
    have f : body (bit false)<body (bit true) := by decide
    cases b
    · simp only [List.mem_cons,Bool.true_eq_false,false_or,←ih.2]
      omega
    exact ⟨by omega,iff_of_false (by omega) (by simp)⟩

theorem emptyInc (w : Word) : inc w=0 ↔ true∉w := by
  obtain ⟨a,b⟩ := order w
  rw [inc,←b];omega

theorem upper (w : Word) : inc w≤2^(5*w.length+2) := by
  have e := (Queue.Binary.bounds (digits w)).2
  rw [size] at e
  rw [inc,show 5*w.length+2=5*w.length+1+1 by omega,Nat.pow_succ]
  omega

theorem sum (u v : Word) : inc (u++v)=inc u+2^(5*u.length)*inc v := by
  have a : zeros (u++v).length=zeros u.length++zeros v.length := by
    rw [zeros,List.length_append,←List.replicate_append_replicate];rfl
  have g (w : Word) :
      2*body (digits w)=2*body (digits (zeros w.length))+inc w := by
    have e := (order w).1
    rw [inc];omega
  have j (x y : Word) : 2*body (digits (x++y))=
      2*body (digits x)+2^(5*x.length)*(2*body (digits y)) := by
    rw [digits,List.flatMap_append,←digits,←digits,appended,size,Nat.mul_add,
      Nat.mul_left_comm 2]
  have p := g (u++v)
  rw [a,j,j,show (zeros u.length).length=u.length by simp [zeros],
    g u,g v,Nat.mul_add _ _ (inc v)] at p
  omega

theorem entry (w : Word) : age 0 (load w)=origin w.length+inc w := by
  have a := (order w).1
  change age 0 (digits w++[false])=age 0 (digits (zeros w.length)++[false])+inc w
  rw [age,age,appended,appended,size,size,show (zeros w.length).length=w.length by simp [zeros],
    Nat.pow_zero,Nat.one_mul,Nat.one_mul,inc]
  omega

theorem blank (j : Nat) : inc (blocks (zeros j))=0 := by
  apply (emptyInc _).mpr
  rw [←List.count_eq_zero,GuardBobbin.many,List.count_eq_zero.mpr (GuardBobbin.noHigh j)]

theorem changed (a b r : Nat) (x y : Word) :
    age 0 (input a b r x y)=origin (span a b r x.length y.length)+Q^a*inc (inner r x y) := by
  rw [input,entry,(extent _ _ _ _ _).1,records,sum,sum,sum,blank,blank,
    (emptyInc _).mpr (GuardBobbin.noHigh 3),GuardBobbin.size,zeros,List.length_replicate,
    Q,←Nat.pow_mul,show 5*(5*a)=25*a by omega]
  simp

end Rule30.Copper.GuardField
