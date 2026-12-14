import Rule30.Quad.CommandPairRead
import Rule30.Quad.CommandPairRoute

/-!
A physical chain of five gates. The first reads the joint result
from the growing word. The next four use the previous output and
an operand recovered from the same two stored bits. This works on
the ordinary inputs and on two families of diagnostic inputs.
-/
namespace Rule30.Quad.Command.Pair
open Compact (Suffix)

def computes (x : Row) (i : Nat) (p q b : Bool) :=
  prior x i=p ∧ data x i=q ∧ result x i=b

def Chain (x : Row) (p q : Bool) :=
  (∀ i<18, computes x i true true true) ∧
  computes x 18 true (nand p q) (nand p q) ∧
  computes x 32 (nand p q) (!p) (!p || q) ∧
  computes x 47 (!p || q) q (p || q) ∧
  computes x 62 (p || q) p (!q || p) ∧
  computes x 64 (!q || p) (!q) (nand p q) ∧
  prior x 65=nand p q ∧
  Drives x 18 13 ∧ Drives x 32 14 ∧ Drives x 47 14 ∧ Drives x 62 1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
private theorem tests :
    (∀ i : Fin 19, (current R i.val).op=Op.imply) ∧
    (current R 32).op=Op.imply ∧ (current R 47).op=Op.imply ∧
    (current R 62).op=Op.imply ∧ (current R 64).op=Op.imply :=
  by decide +kernel

variable {x : Row} {p q : Bool}

theorem accumulates (h : Input x R.wire true) (r : Reads x p q) (i : Nat) (lt : i≤18) :
    prior x i=true := by
  induction i with
  | zero => exact Command.starts h
  | succ i ih =>
    have w : (current R i).op=.imply := tests.1 ⟨i,by omega⟩
    rw [(computer h i).2,(computer h i).1,w,ih (by omega),r.1 i (by omega)]
    rfl

theorem gates (h : Input x R.wire true) (r : Reads x p q) : Chain x p q := by
  obtain ⟨a,b,c,d⟩ := active h
  obtain ⟨e,f,g,j,k⟩ := tests
  have before (i : Nat) (lt : i<18) : computes x i true true true := by
    have w : (current R i).op=.imply := e ⟨i,by omega⟩
    have u := accumulates h r i (by omega)
    have l := r.1 i lt
    refine ⟨u,l,?_⟩
    rw [(computer h _).1,w,u,l]
    rfl
  have t := accumulates h r 18 (by decide)
  obtain ⟨_,q₀,q₁,q₂,q₃,q₄⟩ := r
  have y₀ : result x 18=nand p q := by
    have w : (current R 18).op=.imply := e ⟨18,by decide⟩
    rw [(computer h _).1,w,t,q₀]
    rfl
  have p₁ : prior x 32=nand p q := a.1.trans y₀
  have y₁ : result x 32=(!p || q) := by
    rw [(computer h _).1,f,p₁,q₁]
    cases p <;> cases q <;> rfl
  have p₂ : prior x 47=(!p || q) := b.1.trans y₁
  have y₂ : result x 47=(p || q) := by
    rw [(computer h _).1,g,p₂,q₂]
    cases p <;> cases q <;> rfl
  have p₃ : prior x 62=(p || q) := c.1.trans y₂
  have y₃ : result x 62=(!q || p) := by
    rw [(computer h _).1,j,p₃,q₃]
    cases p <;> cases q <;> rfl
  have p₄ : prior x 64=(!q || p) := d.1.trans y₃
  have y₄ : result x 64=nand p q := by
    rw [(computer h _).1,k,p₄,q₄]
    cases p <;> cases q <;> rfl
  exact ⟨before,⟨t,q₀,y₀⟩,⟨p₁,q₁,y₁⟩,⟨p₂,q₂,y₂⟩,⟨p₃,q₃,y₃⟩,
    ⟨p₄,q₄,y₄⟩,(computer h 64).2.trans y₄,a,b,c,d⟩

theorem chain (m : Mode) (p q : Bool) : Chain (row m p q) p q :=
  gates (ready m p q).1 (measurements m p q)

theorem uneditedChain (p q : Bool) : Chain (run (initial p q) 1088) p q :=
  by rw [←actual];exact chain _ _ _

theorem issuedChain (p q : Bool) : Chain (bank (initial true true) p q) p q :=
  by rw [←earlier];exact chain _ _ _

theorem storedChain (p q : Bool) :
    Chain (Fresh.assign (Fresh.assign (run (initial true true) 1088) 1081 p) 537 q) p q :=
  by rw [←replaceBoth];exact chain _ _ _

theorem restored (h : Input x R.wire true) :
    Input (run x (67*272)) P.wire true := by
  have z := continuing h 67
  have a : prior x 67=true := by
    rw [(computer h 66).2,(computer h 66).1,finalSet]
    rfl
  rw [returns,a] at z
  exact z

theorem readyAgain (m : Mode) (p q : Bool) :
    let z := run (row m p q) (67*272)
    Input z P.wire true ∧ Suffix z 1 (history R (register m p q) 67) := by
  have a := ready m p q
  exact ⟨restored a.1,whole a.1 a.2 67⟩

end Rule30.Quad.Command.Pair
