import Rule30.CouplerStripeRiseScriptGate

/-! One three-round block realizes either order of the same
two distinct slots. The marker bit itself selects a following flip
on both launches, with opposite decisions. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Rise.Offset.Stop.Delay.Pair.Script
open Switch.Register (right Shared)
open Switch.Register (Cycle)
open Depth (spot slot)
attribute [local irreducible] Switch.Register.right
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

variable {x : Row} {a h m n s : Nat} {i j : Int}

theorem exchange (p : Pivot.Enabled x) (l : 0<s) (b : Bool) (u : Rank m i)
    (d : Rank (m+2) j) (v : Visit x (tick s) (if b then j else i))
    (w : Visit x (tick (skip m s)) (if b then i else j)) :
    Instruction x m s b := by
  have g := distinct u d
  have z := slots g (by have := u.depth;omega)
  have y : Small m i := small u (by omega)
  have f : Small m j := small d (by omega)
  cases b with
  | false =>
    simp at v w
    exact ⟨(see p l y v w).2.1 (by omega),
      i,j,u,d,g,z,⟨v,w,writes p y v,writes p f w⟩,high u v,low u w (by omega)⟩
  | true =>
    simp at v w
    exact ⟨(see p l f v w).1 (by omega),
      i,j,u,d,g,z,⟨v,w,writes p f v,writes p y w⟩,low u v (by omega),high u w⟩

theorem issue (p : Prefix x a h) (l : 0<s) (c : m+2≤h)
    (b : Bool) (q : Sync a m s (digit b+8*n)) :
    Instruction x m s b := by
  obtain ⟨i,u⟩ := rank m
  obtain ⟨j,w⟩ := rank (m+2)
  obtain ⟨y,z⟩ := order b q
  have d : 0<skip m s := by have := (beat m s).later;omega
  apply exchange p.enabled l b u w
  · cases b
    · exact p.see l (by simp;omega) y u
    exact p.see l c y w
  cases b
  · exact p.see d c z w
  exact p.see d (by simp;omega) z u

theorem resetZero (p : Prefix x a h) (l : 0<s) (c : m≤h)
    (q : Sync a m s (false.toNat+2*n)) : Turn x m s false := by
  obtain ⟨i,u⟩ := rank m
  have v := p.see l c (odd q) u
  obtain ⟨j,w⟩ := visit p.enabled (show 0<skip m s by have := (beat m s).later;omega)
  have g := (Stop.compare p.enabled v w (v:=9) rfl u).2.1.mpr rfl
  exact (see p.enabled l (small u (by omega)) v w).2.1 g

theorem resetBit (p : Prefix x a h) (l : 0<s) (c : m+1≤h)
    (b : Bool) (q : Sync a m s (b.toNat+2*(false.toNat+2*n))) : Turn x m s b := by
  cases b with
  | false => exact resetZero p l (by omega) q
  | true =>
    obtain ⟨i,u⟩ := rank m
    obtain ⟨j,w⟩ := rank (m+1)
    have v := p.see l c (reset q) w
    have z := p.see (by have := (beat m s).later;omega) (by omega) (carry q) u
    exact (see p.enabled l (small w (by omega)) v z).1 (u.next w)

end Rule30.WriteChain.Select.Bank.Vote.Rise.Offset.Stop.Delay.Pair.Script
