import Rule30.PentaBinary
import Rule30.PentaKey

/-! Count raw appended bits along a path of the compressed FIFO. -/
namespace Rule30.Penta.Tempo
open HiddenTile.Ivy.Fifo (Word line)
set_option Elab.async false

def price (P : Tape) (r : Digit) :=
  if r=4 then 5*P.length else if r=3 then 1 else if r=1 then 2 else 5

def cost (P : Tape) : Tape → Nat
  | [] => 0
  | r::w => price P r + cost P w

def Here (P : Tape) (w : Word) (p : Digit) (v : Tape) (B : Nat) :=
  ∃ t, Binary.read P w t=⟨p,v⟩ ∧ t+(line (Binary.source P) w t).length=B

theorem encodeLen (w : Tape) : (Binary.encode w).length=5*w.length := by
  induction w with
  | nil => rfl
  | cons r w ih =>
    rw [Binary.encode,List.flatMap_cons,List.length_append,←Binary.encode,ih]
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm];rfl

theorem price_eq (P : Tape) (r : Digit) : price P r=(Binary.birth P r).length := by
  have h : ∀r : Digit,r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 := by decide
  rcases h r with rfl|rfl|rfl|rfl|rfl
  · rfl
  · rfl
  · rfl
  · rfl
  exact (encodeLen P).symm

theorem cost.add (P u v : Tape) : cost P (u++v)=cost P u+cost P v := by
  induction u with
  | nil => exact (Nat.zero_add _).symm
  | cons r u ih => rw [List.cons_append,cost,cost,ih,Nat.add_assoc]

theorem cost_eq (P u : Tape) : cost P u=(Binary.children P u).length := by
  induction u with
  | nil => rfl
  | cons r u ih =>
    rw [cost,price_eq,ih,Binary.children,Binary.children,List.flatMap_cons,List.length_append]

theorem init (P v : Tape) : Here P (Binary.input v) 0 v (5*v.length) := by
  exact ⟨0,Binary.start v,(Nat.zero_add _).trans (encodeLen v)⟩

end Rule30.Penta.Tempo
