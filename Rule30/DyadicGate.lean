import Rule30.DyadicDegree

/-!
At any level i, take checkpoints 2^i steps apart. The next three
raw digits perform a polarity-adjusted Toffoli on the last digit.
For one starting phase the polarities are constant at every visit.
The target can be independently replaced while its higher context
is left unchanged.
-/
namespace Rule30.Dyadic
open Diagonal.Packets
open Ground (right)

structure Mask where
  x : Bool
  y : Bool
  z : Bool
  deriving Repr, DecidableEq

namespace Mask

def apply (p : Mask) (x y z : Bool) := (z ^^ p.z) ^^ ((x ^^ p.x) && (y ^^ p.y))

theorem active (p : Mask) (x y z : Bool) :
    (p.apply x y z ^^ p.apply (!x) y z)=(y ^^ p.y) := by
  rcases p with ⟨a,b,c⟩
  decide +revert +kernel

theorem nonlinear (p : Mask) (x y z : Bool) :
    (p.apply x y z ^^ p.apply (!x) y z ^^ p.apply x (!y) z ^^ p.apply (!x) (!y) z)=true := by
  rcases p with ⟨a,b,c⟩
  decide +revert +kernel

end Mask

namespace Tower
variable (c : Tower)

def input (x y : Bool) := set (set (fun _ => false) 0 x) 1 y

def bit (x y : Bool) := c.trigger (input x y) 2

def mask : Mask :=
  let a := c.bit false false
  let u := a ^^ c.bit false true
  let v := a ^^ c.bit true false
  ⟨u,v,a ^^ (u && v)⟩

theorem odd :
    (c.bit false false ^^ c.bit false true ^^ (c.bit true false ^^ c.bit true true))=true :=
  c.full 2 (fun _ => false)

private theorem normalize (a b d e x y z : Bool) (h : (a ^^ b ^^ (d ^^ e))=true) :
    let p : Mask := ⟨a ^^ b,a ^^ d,a ^^ ((a ^^ b) && (a ^^ d))⟩
    (z ^^ (if x then (if y then e else d) else (if y then b else a)))=p.apply x y z := by
  decide +revert +kernel

theorem toffoli (u : Bits) :
    c.advance u 2=c.mask.apply (u 0) (u 1) (u 2) := by
  have h : c.trigger u 2=c.bit (u 0) (u 1) := by
    apply c.control
    intro i hi
    rcases (by omega : i=0 ∨ i=1) with e|e
    · subst i;rfl
    · subst i;rfl
  rw [advance,h]
  have e := normalize _ _ _ _ (u 0) (u 1) (u 2) c.odd
  cases a : u 0 <;> cases b : u 1 <;> rw [a,b] at e <;> exact e

theorem at_visit (m : Nat) :
    right (c.state m) c.stride (c.loc 2)=
      c.mask.apply (c.state m (c.loc 0)) (c.state m (c.loc 1)) (c.state m (c.loc 2)) := by
  rw [show right (c.state m) c.stride=c.state (m+1) by rw [← c.step,Nat.mul_one]]
  change c.sequence.read (m+1) 2=_
  rw [c.ordinary,c.toffoli]
  rfl

theorem replace_target (m : Nat) (r : Row) (h : Above r (c.state m) (c.loc 2)) :
    right r c.stride (c.loc 2)=c.mask.apply (r (c.loc 0)) (r (c.loc 1)) (r (c.loc 2)) := by
  rw [h _ (c.order (by decide : 0<2)),h _ (c.order (by decide : 1<2))]
  have e := h.drive c.stride
  rw [c.at_visit] at e
  simp only [Mask.apply] at e ⊢
  exact (show ∀ a b d u v : Bool,
    (a ^^ b)=(d ^^ u ^^ v ^^ d) → a=(b ^^ u ^^ v) by decide) _ _ _ _ _ e

theorem panel (m i k : Nat) :
    let r := c.state (m+2^i*k)
    right r (c.period i) (c.loc (i+2))=
      (c.focus m i).mask.apply (r (c.loc i)) (r (c.loc (i+1))) (r (c.loc (i+2))) := by
  have h := (c.focus m i).at_visit k
  rw [c.focused] at h
  exact h

end Tower
end Rule30.Dyadic
