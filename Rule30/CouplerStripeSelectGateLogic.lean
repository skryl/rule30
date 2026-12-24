import Rule30.CouplerStripeSelectReturnRepeat

/-! Use both arriving bits to choose the next address. Sixteen receiver words implement all sixteen functions on the same schedule. -/
namespace Rule30.WriteChain.Select.Gate
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

open Switch.Register (right advance Shared)
open Return (Lower Dock)

abbrev Table := Bool → Bool → Bool

def word4 : Bool → Bool → Bool → Bool → Nat
  | false, false, false, false => 426
  | true, false, false, false => 2128
  | false, true, false, false => 522
  | true, true, false, false => 847
  | false, false, true, false => 1166
  | true, false, true, false => 55785
  | false, true, true, false => 3449
  | true, true, true, false => 855
  | false, false, false, true => 854
  | true, false, false, true => 3448
  | false, true, false, true => 55784
  | true, true, false, true => 1167
  | false, false, true, true => 846
  | true, false, true, true => 523
  | false, true, true, true => 2129
  | true, true, true, true => 427

def pattern (f : Table) := word4 (f false false) (f false true) (f true false) (f true true)

def frame (f : Table) (v : Nat) := evolve (pattern f ||| (v <<< 16)) 8 % 1024

def slot (c p z : Bool) : Nat :=
  if c then (if p then 635 else 787)
  else if p then (if z then 758 else 246)
  else if z then 550 else 38

def observe (u : Nat) (k : Nat) := evolve u k % 4

def chart (a b c d : Bool) : Table :=
  fun i j => if i then (if j then d else c) else if j then b else a

theorem represent (f : Table) :
    chart (f false false) (f false true) (f true false) (f true true)=f := by
  funext i j
  cases i <;> cases j <;> rfl

theorem short (f : Table) : pattern f<2^16 := by
  have h (a b c d : Bool) : word4 a b c d<2^16 := by decide +revert +kernel
  exact h _ _ _ _

theorem lookup (f : Table) (c p z : Bool) :
    observe (frame f (slot c p z)) 4=(2+(f c p).toNat) := by
  rw [←represent f]
  have h (a b e d i j k : Bool) :
      observe (frame (chart a b e d) (slot i j k)) 4=(2+(chart a b e d i j).toNat) := by
    decide +revert +kernel
  exact h _ _ _ _ _ _ _

end Rule30.WriteChain.Select.Gate
