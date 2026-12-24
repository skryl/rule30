import Rule30.CouplerStripeRiseScriptAddress

/-! A finite prefix of an advanced row suffices. Introducing
the first difference in a skipped position caps every deeper scan
at precisely that position, uniformly over all farther cells. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Rise.Offset.Stop.Delay.Pair.Script
open Switch.Register (right Shared)
open Switch.Register (Cycle)
open Depth (spot slot)
attribute [local irreducible] Switch.Register.right
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

abbrev seed := Depth.base true

structure Prefix (x : Row) (a h : Nat) : Prop where
  enabled : Pivot.Enabled x
  see : ∀{m s : Nat} {j : Int},0<s → m≤h → Index a m s → Rank m j → Visit x (tick s) j

structure Cap (x : Row) (a h : Nat) (i : Int) : Prop where
  enabled : Pivot.Enabled x
  hole : Hole h i
  diff : Diff x (frame seed a) i

variable {x : Row} {a m n s h : Nat} {i j : Int}

theorem uncut (a h : Nat) : Prefix (frame seed a) a h := by
  have p := shifted Pivot.original a
  refine ⟨p,?_⟩
  rintro m s j l _ ⟨v,e⟩ k
  apply observed p l
  change First (frame (frame seed a) s) j
  rw [add,e]
  exact (k.occurs v).first

theorem Cap.mismatch (g : Cap x a h i) : Mismatch x 0 a i := by
  refine ⟨by have := g.hole.bound;omega,?_⟩
  rw [show frame x 0=x by simp [frame,tick]]
  exact g.diff

theorem Cap.initial (g : Cap x a h i) : Prefix x a h := by
  refine ⟨g.enabled,?_⟩
  rintro m s j l u ⟨v,e⟩ k
  obtain ⟨r,b⟩ := visit g.enabled l
  have f := g.mismatch.compare (v:=v) g.enabled k b (by omega)
  rwa [f.1 ((g.hole.separates k).1.mpr u)] at b

theorem Cap.deep (g : Cap x a h i) (l : 0<s) (u : h<m) (z : Index a m s) :
    Visit x (tick s) i := by
  obtain ⟨v,e⟩ := z
  obtain ⟨r,b⟩ := visit g.enabled l
  obtain ⟨j,k⟩ := rank m
  have f := g.mismatch.compare (v:=v) g.enabled k b (by omega)
  rwa [f.2.1 ((g.hole.separates k).2.mpr u)] at b

theorem Cap.last (g : Cap x a h i) (l : 0<s) (z : Index a (h+1) s) :
    Last x i := (Stop.last g.enabled ⟨_,l,g.deep l (by omega) z⟩).mpr g.hole.missing

end Rule30.WriteChain.Select.Bank.Vote.Rise.Offset.Stop.Delay.Pair.Script
