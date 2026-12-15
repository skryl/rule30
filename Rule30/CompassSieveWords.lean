import Rule30.CompassSieveMachine
import Rule30.CompassQueueMaskSearch

/-!
Each complete packet of six datum tokens contributes three work
tokens in the initial pass. A dormant packet takes just as many
pops without contributing work. A final calibration field uses
only the right operand.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Sieve

open Abacus (Word copies datum payload Acts Segment)
open Queue.Mask (blanks)

def block := copies (datum source) 6
def bank (z : Nat) := copies (payload source) (3*z)
def slots (k : Nat) := k*Abacus.period source

def piece (k z : Nat) := copies block z ++ blanks (slots (k-z))
def weight (u : Word) := u.count true
def span (n : Nat) := slots (capacity n)

def field (n c a : Nat) := piece (capacity n) (fill n c a)
def filler (n : Nat) (u : Word) (b : Nat) :=
  let t := target n u.length
  piece t (t-weight u*fill n (weight u) b)

def right (n : Nat) (u : Word) (b : Nat) := filler n u b ++ Abacus.ender
def left (n : Nat) (u : Word) (a : Nat) :=
  Queue.Mask.tape (field n (weight u) a) u
def input (n : Nat) (u : Word) (a b : Nat) := left n u a ++ right n u b
def bits (n h : Nat) := span n*h + (slots (target n h)+2)

theorem idle (k : Nat) : Acts source 0 (blanks (slots k)) 0 [] := by
  induction k with
  | zero => exact .nil _ _
  | succ k ih =>
    have a : Acts source 0 (blanks (Abacus.period source)) 0 [] := by
      exact (Abacus.skip source 0 (Abacus.period source)).wrap
    rw [slots,Nat.succ_mul,blanks,←List.replicate_append_replicate]
    exact ih.join a

theorem fixed : block.length=Abacus.period source := by
  rw [block,Abacus.span]
  rfl

theorem produce (z : Nat) : Acts source 0 (copies block z) 0 (bank z) := by
  have a : Acts source 0 block 0 (copies (payload source) 3) :=
    Abacus.accumulate source 0 6
  have b := a.many z
  rw [Abacus.manyCopies,Nat.mul_comm z 3] at b
  exact b

theorem yield (k z : Nat) : Acts source 0 (piece k z) 0 (bank z) := by
  have g := (produce z).join (idle (k-z))
  rw [List.append_nil] at g
  exact g

theorem size (k z : Nat) (h : z≤k) : (piece k z).length=slots k := by
  rw [piece,List.length_append,Abacus.span,fixed,blanks,List.length_replicate,slots,slots,
    ←Nat.add_mul,Nat.add_sub_of_le h]

theorem fieldSize (n c a : Nat) (l : a≤n) : (field n c a).length=span n :=
  size _ _ (fits _ _ _ l)

theorem length (n a b : Nat) (u : Word) (l : a≤n) :
    (input n u a b).length=bits n u.length := by
  unfold input left right filler
  dsimp only
  rw [List.length_append,Queue.Mask.size,fieldSize _ _ _ l,List.length_append,
    size _ _ (Nat.sub_le ..)]
  rfl

theorem add (i j : Nat) : bank (i+j)=bank i++bank j := by
  rw [bank,Nat.mul_add,Abacus.combine];rfl

theorem masked (n c a : Nat) (l : a≤n) (u : Word) :
    Acts source 0 (Queue.Mask.tape (field n c a) u) 0 (bank (weight u*fill n c a)) := by
  induction u with
  | nil => simp [Queue.Mask.tape,weight,bank,copies];exact .nil _ _
  | cons b u ih =>
    rw [Queue.Mask.tape,weight,List.count_cons]
    cases b
    · rw [if_neg (by decide),if_neg (by decide),Nat.add_zero,fieldSize _ _ _ l]
      exact (idle _).join ih
    rw [if_pos rfl,if_pos (by decide : (true==true)=true),Nat.succ_mul,Nat.add_comm,add]
    exact (yield _ _).join ih

def work (n : Nat) (u : Word) (a b : Nat) :=
  target n u.length+weight u*fill n (weight u) (a-b)

theorem total (n a b : Nat) (u : Word) (e : b≤a) (l : a≤n) :
    weight u*fill n (weight u) a+
      (target n u.length-weight u*fill n (weight u) b)=work n u a b := by
  have f : weight u*fill n (weight u) b≤target n u.length :=
    Nat.le_trans (Nat.mul_le_mul_left _ (fits _ _ _ (by omega)))
      (room _ _ _ List.count_le_length)
  have g := Nat.mul_le_mul_left (weight u) (Nat.mul_le_mul_left (scale n (weight u)) e)
  unfold work fill at *
  rw [Nat.mul_sub,Nat.mul_sub]
  omega

theorem accumulate (n a b : Nat) (u : Word) (e : b≤a) (l : a≤n) :
    Acts source 0 (left n u a++filler n u b) 0 (bank (work n u a b)) := by
  rw [←total _ _ _ _ e l,add]
  exact (masked n _ _ l _).join (yield _ _)

end Rule30.Rotor.Front.Pair.Compass.Sieve
