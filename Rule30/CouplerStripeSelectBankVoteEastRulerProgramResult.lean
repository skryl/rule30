import Rule30.CouplerStripeSelectBankVoteEastRulerProgramField
import Rule30.CouplerStripeSelectBankVoteEastRulerProgramLiteral

/-! A literal n-bit program precedes a free changing
w-bit counter word on one physical chain. One spacing works
for every program and every counter word of the chosen widths. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray Agree)
attribute [local irreducible] Carrier.ray
open Switch.Register (right Shared Cycle)
attribute [local irreducible] Switch.Register.right
open Bridge (Point place)
attribute [local irreducible] Strip.cutoff Strip.lag Strip.required
open Bridge (Before)

def common (n w : Nat) := spacing n (2^(high n+14)) w

variable {x : Row} {u : Nat → Bool} {n s w : Nat} {q : Nat → Point}

theorem runs (v : Holds x u n) (w : Nat) :
    ∃q,Field x u n (common n w) w q := by
  obtain ⟨q,a⟩ := ranks v.seed (scheduled v.seed)
  exact ⟨_,field (ready a v.toLayout w) v⟩

theorem together (a : Field x u n s w q) (l : Nat) (y : Nat → Bool) :
    ∃m k r,l≤m ∧ m<l+2^w ∧ Selected x u n s q m k r ∧
      Index.Match (control x n (s*m)) u n ∧ Index.Match (times x n s q m) y w := by
  obtain ⟨d,b,z,_⟩ := a.waits.enumerates l w y
  obtain ⟨k,r,f⟩ := a.each (l+d)
  exact ⟨l+d,k,r,by omega,by omega,f,f.program.bits,z⟩

theorem answers (a : Field x u n s w q) (l : Nat) (y : Nat → Bool) :
    ∃m k r,l≤m ∧ m<l+2^w ∧ Selected x u n s q m k r ∧
      Index.Match (control x n (s*m)) u n ∧ Index.Match (data x n s q m) y w := by
  obtain ⟨d,b,z,_⟩ := a.outputs.enumerates l w y
  obtain ⟨k,r,f⟩ := a.each (l+d)
  exact ⟨l+d,k,r,by omega,by omega,f,f.program.bits,z⟩

theorem binary (n w : Nat) (u : Nat → Bool) :
    ∃q,Field (load u n) u n (common n w) w q ∧
      ∀l y,∃m k r,l≤m ∧ m<l+2^w ∧ Selected (load u n) u n (common n w) q m k r ∧
        Index.Match (control (load u n) n (common n w*m)) u n ∧
        Index.Match (times (load u n) n (common n w) q m) y w := by
  obtain ⟨q,a⟩ := runs (loaded u n) w
  exact ⟨q,a,together a⟩

end Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program
