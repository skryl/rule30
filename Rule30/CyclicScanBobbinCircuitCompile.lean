import Rule30.CyclicScanBobbinCircuitBoard

/-! Compile an arbitrary tree of AND and NOR. At every node the current child signals occupy the parent template before its first sweep. Arbitrarily many formulas can run side by side. No value is consulted while the layout is constructed. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Circuit
open HiddenTile.Ivy.Fifo (Word line)
set_option Elab.async false

variable {ι : Type} {k : Nat} {σ : ι → Bool} {u v : Tape} {x y : Board ι}

def Slot.connect (n : Nat) (left right : Board ι) : Slot → Board ι
  | .fixed r => Circuit.fixed n [r]
  | .first => left
  | .second => right

def Gate.install (g : Gate) (n : Nat) (left right : Board ι) :=
  g.plan.flatMap (Slot.connect n left right)

theorem wires (ps : List Slot) (a : Runs k (values σ x) u) (b : Runs k (values σ y) v) :
    Runs k (values σ (ps.flatMap (Slot.connect k x y))) (ps.flatMap (Slot.emit u v)) := by
  induction ps with
  | nil => exact Runs.neutral _
  | cons z ps ih =>
    rw [List.flatMap_cons,List.flatMap_cons,values.append]
    apply Runs.append _ ih
    cases z with
    | fixed r => exact fixed.produces σ _ _
    | first => exact a
    | second => exact b

/-- A formula is supplied before the variable assignment. Subtrees can
be copied into several different positions in the same physical word. -/
inductive Formula (ι : Type) where
  | input (p : Input ι)
  | node (g : Gate) (a b : Formula ι)

namespace Formula

def depth : Formula ι → Nat
  | .input _ => 0
  | .node _ a b => max a.depth b.depth+1

def value (σ : ι → Bool) : Formula ι → Bool
  | .input p => p.read σ
  | .node g a b => g.result (a.value σ) (b.value σ)

def layout : Nat → Formula ι → Board ι
  | n,.input p => signal (3*n) p
  | 0,.node _ _ _ => []
  | n+1,.node g a b => g.install (3*n) (a.layout n) (b.layout n)

def compile (a : Formula ι) := a.layout a.depth

theorem correct (σ : ι → Bool) (a : Formula ι) (h : a.depth≤k) :
    Runs (3*k) (values σ (a.layout k)) (pulse (a.value σ)) := by
  induction a generalizing k with
  | input p => rw [layout,value];exact signal.produces σ _ _
  | node g a b ia ib =>
    cases k with
    | zero => simp [depth] at h
    | succ n =>
      rw [depth] at h
      rw [Nat.mul_succ,layout,value]
      exact (wires g.plan (ia (k:=n) (by omega)) (ib (k:=n) (by omega))).chain
        (g.fires (a.value σ) (b.value σ))

theorem generated (σ : ι → Bool) (g : Gate) (a b : Formula ι)
    (h : max a.depth b.depth≤k) :
    let w := tape σ ((node g a b).layout (k+1))
    read w (stamp w (3*k))=⟨0,g.apply (pulse (a.value σ)) (pulse (b.value σ))⟩ := by
  dsimp only
  rw [layout]
  exact actual (wires g.plan (a.correct σ (k:=k) (by omega)) (b.correct σ (k:=k) (by omega)))

theorem computed (σ : ι → Bool) (a : Formula ι) :
    let w := tape σ a.compile
    read w (stamp w (3*a.depth))=⟨0,pulse (a.value σ)⟩ :=
  actual (a.correct σ (Nat.le_refl _))

def batch (d : Nat) (gs : List (Formula ι)) := gs.flatMap (layout d)
def signals (σ : ι → Bool) (gs : List (Formula ι)) := gs.flatMap (fun g => pulse (g.value σ))

theorem grouped (σ : ι → Bool) (gs : List (Formula ι)) (h : ∀g∈gs,g.depth≤k) :
    Runs (3*k) (values σ (batch k gs)) (signals σ gs) := by
  induction gs with
  | nil => exact Runs.neutral _
  | cons a gs ih =>
    rw [batch,List.flatMap_cons,signals,List.flatMap_cons,values.append]
    exact (a.correct σ (h a (by simp))).append (ih (fun g hg => h g (by simp [hg])))

end Formula

end Rule30.ForwardLoom.Bobbin.Fifo.Circuit
