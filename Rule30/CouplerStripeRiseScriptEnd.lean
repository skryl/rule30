import Rule30.CouplerStripeRiseScriptObserver
import Rule30.CouplerStripeRiseScriptLoad

/-! With every input digit consumed, a blank digit repeats.
A single changed site in a rank gap produces a tie at its precise
round. It may be arbitrarily far beyond the last instruction. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Rise.Offset.Stop.Delay.Pair.Script
open Switch.Register (right Shared)
open Switch.Register (Cycle)
open Depth (spot slot)
attribute [local irreducible] Switch.Register.right
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

variable {x : Row} {a m h n s t : Nat} {i : Int}

theorem blank (p : Prefix x a h) (c : m≤h) (q : Sync a m s 0) (f : Follow x m s) :
    Turn x m s false ∧ Follow x (m+1) (jump m s false) ∧
    Sync a (m+1) (jump m s false) 0 := by
  have z := resetZero (n:=0) p f.pos c q
  exact ⟨z,.step f z,half false q⟩

theorem padding (p : Prefix x a h) (q : Sync a m s 0) (f : Follow x m s)
    (l : m≤n) (c : n≤h+1) : ∃t,Follow x n t ∧ Sync a n t 0 := by
  induction n with
  | zero =>
    have e : m=0 := by omega
    subst m
    exact ⟨_,f,q⟩
  | succ n ih =>
    by_cases w : m=n+1
    · subst m
      exact ⟨_,f,q⟩
    obtain ⟨t,d,g⟩ := ih (by omega) (by omega)
    exact ⟨_,(blank p (by omega) g d).2⟩

theorem silent (a n : Nat) : ¬Alert (load a) n := by
  intro d
  have y := (uncut a 0).enabled
  obtain ⟨i,z,_⟩ := d.result y
  exact z.finite y (loadWide a)

theorem tie (g : Cap x a h i) (q : Sync a (h+1) s 0)
    (f : Follow x (h+1) s) : Seen x (h+1) s .eq := by
  obtain ⟨b,z⟩ := order (n:=0) false q
  have v := g.deep f.pos (m:=h+1) (by omega) b
  have l : 0<skip (h+1) s := by have := (beat (h+1) s).later;omega
  have w := g.deep l (m:=h+1+2) (by omega) z
  obtain ⟨j,r,d⟩ := g.hole.later
  have u : Small (h+1) i := short (small r (by omega)) (by omega)
  exact (see g.enabled f.pos u v w).2.2 rfl

theorem stop (g : Cap x a h i) (q : Sync a m s 0)
    (f : Follow x m s) (l : m≤h+1) (n : Nat) :
    Alert x n ↔ n=h+1 := by
  obtain ⟨t,d,y⟩ := padding g.initial q f l (Nat.le_refl _)
  have w : Alert x (h+1) := ⟨t,d,tie g y d⟩
  obtain ⟨r,u,b⟩ := w.result g.enabled
  constructor
  · intro z
    obtain ⟨j,v,a'⟩ := z.result g.enabled
    rw [equal v u] at a'
    exact only a' b
  rintro rfl
  exact w

end Rule30.WriteChain.Select.Bank.Vote.Rise.Offset.Stop.Delay.Pair.Script
