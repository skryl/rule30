import Rule30.WatchHold

/-!
Sixteen opcodes on physical sites 17 and 18 compute into the
phase of the live alternating bit. Any number of additional update
pairs preserve the result. A one-pass change inverts it.
-/
namespace Rule30.Watched.Control

theorem bit_flip (cs : List Nat) (w i : Nat) :
    input cs (w ^^^ 2^i)=flip (input cs w) (2+↑i) := by
  funext j
  rw [flip]
  by_cases h : 2≤j
  · obtain ⟨k,rfl⟩ : ∃ k : Nat,j=2+↑k := ⟨(j-2).toNat,by omega⟩
    rw [operand,operand,Nat.testBit_xor,Nat.testBit_two_pow]
    by_cases b : i=k
    · simp [b]
    rw [if_neg (by omega)]
    simp [b,Ne.symm b]
  rw [if_neg (by omega)]
  by_cases e : j=1
  · rw [e,input,input,launch,launch,edge,edge];simp [Nat.testBit_shiftLeft]
  obtain ⟨k,rfl⟩ : ∃ k : Nat,j= -↑k := ⟨(-j).toNat,by omega⟩
  rw [input,input,launch,launch,left,left]

namespace Delayed

open Gates (Op result)

def layout (g : Op) : Nat :=
  match g.val with
  | 0 => 0x1 | 1 => 0x6569 | 2 => 0x67d39 | 3 => 0x214a2
  | 4 => 0x2d19 | 5 => 0x1c09 | 6 => 0x7539 | 7 => 0x25df0
  | 8 => 0x420d | 9 => 0x46e59 | 10 => 0x9ed | 11 => 0xe2c09
  | 12 => 0x673f0 | 13 => 0x677f6 | 14 => 0x64ef | _ => 0x52

def load (g : Op) (a b : Bool) :=
  layout g ||| (a.toNat <<< 15) ||| (b.toNat <<< 16)
def present (w : Nat) (g : Op) (a b : Bool) := w%2^64=load g a b

private theorem table : ∀ g : Op, ∀ a b : Bool,
    let w := load g a b
    w.testBit 15=a ∧ w.testBit 16=b ∧
    quietFor w 13=true ∧ Locked (word w 13) ∧ (word w 13).testBit 0=result g a b :=
  by unfold Locked;decide +kernel

variable {g : Op} {a b : Bool} {w : Nat}

theorem sites (h : present w g a b) (cs : List Nat) :
    input cs w 17=a ∧ input cs w 18=b := by
  have m : Match w (load g a b) 64 := Match.same h
  exact ⟨(operand _ _ 15).trans ((m _ (by decide)).trans (table g a b).1),
    (operand _ _ 16).trans ((m _ (by decide)).trans (table g a b).2.1)⟩

theorem apart (cs : List Nat) (g : Op) (a b : Bool) (i : Int) (u : i≠17) (v : i≠18) :
    input cs (load g a b) i=input cs (layout g) i := by
  by_cases hi : 2≤i
  · obtain ⟨j,rfl⟩ : ∃ j : Nat,i=2+↑j := ⟨(i-2).toNat,by omega⟩
    have z (d : Bool) (n : Nat) (h : j≠n) : (d.toNat <<< n).testBit j=false := by
      cases d <;> simp [Nat.testBit_shiftLeft]
      intro hi
      apply Nat.testBit_lt_two_pow
      exact Nat.lt_of_lt_of_le (by decide : 1<2^1) (Nat.pow_le_pow_right (by decide) (by omega))
    rw [operand,operand,load,Nat.testBit_or,Nat.testBit_or,z _ _ (by omega),z _ _ (by omega),
      Bool.or_false,Bool.or_false]
  by_cases h : i=1
  · rw [h,input,input,launch,launch,edge,edge];simp [Nat.testBit_shiftLeft]
  obtain ⟨k,rfl⟩ : ∃ k : Nat,i= -↑k := ⟨(-i).toNat,by omega⟩
  rw [input,input,launch,launch,left,left]

theorem ready (h : present w g a b) :
    live w 13 ∧ Locked (word w 13) ∧ (word w 13).testBit 0=result g a b := by
  have m : Match w (load g a b) (12+4*13) := Match.same h
  obtain ⟨e,z,r⟩ := (table g a b).2.2
  refine ⟨m.symm.live _ (by decide) ((checks _ _).mp e),?_,
    ((m.later 13) 0 (by decide)).trans r⟩
  unfold Locked
  rw [(m.later 13).clip]
  exact z

private theorem add (w i j : Nat) : word w (i+j)=word (word w i) j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [←Nat.add_assoc,succ,ih,succ _ j]

theorem retain (h : present w g a b) (j : Nat) :
    live w (13+j) ∧ Locked (word w (13+j)) := by
  obtain ⟨p,q,_⟩ := ready h
  constructor
  · intro i hi
    by_cases lt : i<13
    · exact p i lt
    rw [show i=13+(i-13) by omega,add]
    exact (q.forever _).stable.2.1
  rw [add]
  exact q.forever _

theorem latched (h : present w g a b) (n : Nat) :
    (word w (13+2*n)).testBit 0=result g a b := by
  rw [add,parity (ready h).2.1,(ready h).2.2]

theorem execute (h : present w g a b) (n : Nat) :
    let s := input (program (13+2*n)) w
    run s (52+8*n) 2=result g a b ∧
    (if result g a b then First s (53+8*n) else ¬ alarm.eventually s) := by
  have a := release (retain h (2*n)).1
  rw [show 4*(13+2*n)=52+8*n by omega,show 52+8*n+1=53+8*n by omega,latched h] at a
  exact a

theorem reports (h : present w g a b) (n : Nat) :
    alarm.eventually (input (program (13+2*n)) w) ↔ result g a b=true := by
  rw [decision (retain h _).1,latched h]

theorem invert (h : present w g a b) (n : Nat) :
    alarm.eventually (input (program (13+2*n+1)) w) ↔ result g a b=false := by
  rw [Nat.add_assoc,decision (retain h (2*n+1)).1,←Nat.add_assoc,succ,(retain h (2*n)).2.change.2,latched h]
  simp

end Delayed
end Rule30.Watched.Control
