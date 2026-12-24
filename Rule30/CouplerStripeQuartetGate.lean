import Rule30.CouplerStripeQuartetController
import Rule30.CouplerStripeWeftResult

/-! An operation acts on the old physical value and writes its
replacement. The result then chooses between an invertible update
and an unconditional write to the next cell. -/
namespace Rule30.WriteChain.Quartet
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray)

theorem applyWord (x : Row) (k : Int) (t : Nat) :
    target x k (t+1)=Weft.gate (word x k t) (target x k t) := by
  rw [target,Carrier.advance,show k+8-2=k+6 by omega,show k+8-1=k+7 by omega]
  rfl

theorem nextCell (x : Row) (k : Int) (t : Nat) :
    memory x k (t+1)=Weft.gate ((word x k t).2,target x k t) (memory x k t) := by
  rw [memory,Carrier.advance,show k+9-2=k+7 by omega,show k+9-1=k+8 by omega]
  rfl

theorem functions (x : Row) (k : Int) (t : Nat) (f : Bool → Bool)
    (h : word x k t=Weft.instruction f) :
    target x k (t+1)=f (target x k t) := by
  rw [applyWord,h,Weft.realize]

def Branch (x : Row) (k : Int) (t : Nat) (b : Bool) :=
  word x k t=(!b,true) ∧ target x k (t+1)=b ∧
    memory x k (t+2)=
      (if b then !(word x k (t+1)).2 else (word x k (t+1)).2 ^^ memory x k (t+1))

theorem dispatch {x : Row} {k : Int} {t : Nat} {b : Bool}
    (e : word x k t=(!b,true)) : Branch x k t b := by
  have a : target x k (t+1)=b := by rw [applyWord,e];simp [Weft.gate]
  refine ⟨e,a,?_⟩
  rw [show t+2=t+1+1 by omega,nextCell,a]
  cases b <;> simp [Weft.gate]

variable {x : Row} {k : Int} {s P : Nat}

theorem Writes.issue (h : Writes x k P s) (u : Nat) (l : s≤u)
    (f : Bool → Bool) : ∃t,u<t ∧ t≤u+2*P+18 ∧
      word x k t=Weft.instruction f ∧ target x k (t+1)=f (target x k t) := by
  obtain ⟨t,a,b,c⟩ := h u l (Weft.instruction f).1 (Weft.instruction f).2
  exact ⟨t,a,b,c,functions _ _ _ f c⟩

theorem Writes.branches (h : Writes x k P s) (u : Nat) (l : s≤u)
    (b : Bool) : ∃t,u<t ∧ t≤u+2*P+18 ∧ Branch x k t b := by
  obtain ⟨t,a,g,e⟩ := h u l (!b) true
  exact ⟨t,a,g,dispatch e⟩

end Rule30.WriteChain.Quartet
