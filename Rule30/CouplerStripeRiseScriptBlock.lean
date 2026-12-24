import Rule30.CouplerStripeRiseScriptSwap

/-! After emitting the instruction, two more comparisons move
the observer to the next pair. Their outcomes are forced. The
initial phase loses exactly one octal digit in this block. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Rise.Offset.Stop.Delay.Pair.Script
open Switch.Register (right Shared)
open Switch.Register (Cycle)
open Depth (spot slot)
attribute [local irreducible] Switch.Register.right
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def endAt (m s : Nat) (b : Bool) :=
  jump (m+2) (jump (m+1) (jump m s b) b) false

structure Block (x : Row) (m s : Nat) (b : Bool) : Prop where
  issue : Instruction x m s b
  second : Turn x (m+1) (jump m s b) b
  third : Turn x (m+2) (jump (m+1) (jump m s b) b) false

variable {x : Row} {m a s n h : Nat} {b c : Bool}

theorem Block.unique (y : Block x m s b) (v : Block x m s c) : b=c :=
  y.issue.verdict.unique v.issue.verdict

theorem positive (m s : Nat) (b : Bool) : s<endAt m s b :=
  Nat.lt_trans (grows ..) (Nat.lt_trans (grows ..) (grows ..))

theorem nextSync (q : Sync a m s (digit b+8*n)) :
    Sync a (m+3) (endAt m s b) n :=
  half false (half b (first b q))

theorem block (p : Prefix x a h) (l : 0<s) (c : m+2≤h)
    (b : Bool) (q : Sync a m s (digit b+8*n)) :
    Block x m s b := by
  have f := first b q
  have u : 0<jump m s b := Nat.lt_trans l (grows ..)
  exact ⟨issue p l c b q,resetBit p u c b f,
    resetZero p (Nat.lt_trans u (grows ..)) c (half b f)⟩

def Program (x : Row) (m s : Nat) : List Bool → Nat → Prop
  | [], t => s=t
  | b::bs, t => Block x m s b ∧ Program x (m+3) (endAt m s b) bs t

theorem runWord (p : Prefix x a h) (l : 0<s) (bs : List Bool)
    (c : m+3*bs.length≤h+1) (q : Sync a m s (code bs)) :
    ∃t,s≤t ∧ Program x m s bs t ∧ Sync a (m+3*bs.length) t 0 := by
  induction bs generalizing m s with
  | nil =>
    simp [code] at q
    exact ⟨s,Nat.le_refl _,rfl,by simpa using q⟩
  | cons b bs ih =>
    rw [code] at q
    rw [List.length_cons] at c ⊢
    have v := positive m s b
    obtain ⟨t,y,w,z⟩ := ih (by omega) (by omega) (nextSync q)
    exact ⟨t,by omega,⟨block p l (by omega) b q,w⟩,by
      rwa [show m+3*(bs.length+1)=m+3+3*bs.length by omega]⟩

end Rule30.WriteChain.Select.Bank.Vote.Rise.Offset.Stop.Delay.Pair.Script
