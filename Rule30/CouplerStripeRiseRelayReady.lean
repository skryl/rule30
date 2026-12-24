import Rule30.CouplerStripeRiseRelayPins

/-! After waiting for the common eastern phase the old
clock detector applies. No intervening changes to the row are made. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Rise.Offset.Stop.Delay.Relay
open Switch.Register (right Shared)
open Switch.Register (Cycle)
open Depth (spot slot)
attribute [local irreducible] Switch.Register.right
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def wait (e : Nat) := 131072-e

def row (x : Row) (e : Nat) := right x (wait e)

def shift (m : Nat) (u : Bool) := (if u then 2^m else 0)+1

variable {x : Row} {i : Int} {m e : Nat} {u z : Bool}

theorem track (x : Row) (e t : Nat) :
    right (row x e) t=right x (wait e+t) := (Switch.Register.add ..).symm

theorem ready (p : Pins x i e u z) (h : Setup m i e) (g : Pivot.Edge x) :
    Pivot.Enabled (row x e) := by
  obtain ⟨j,w⟩ := g
  have a := h.rank.depth
  have y := h.phase
  have f : Shared (-14) (row x e) (Depth.base true) := by
    intro l v
    have d := p.head.after (wait e) l (by omega)
    rw [←Switch.Register.add,show e+wait e=131072 by unfold wait;omega] at d
    exact d.trans (seedCycle _ v)
  have low (r : Int) (b : -14≤r) (l : r<0) := (f r b).trans (Depth.origin _ _ l)
  exact ⟨⟨fun j v => f _ (by omega),low _ (by decide) (by decide),
    low _ (by decide) (by decide)⟩,low _ (by decide) (by decide),_,western w _⟩

theorem original (h : Setup m i e) (u : Bool) :
    row (reference m e u) e=frame seed (shift m u) := by
  have y := h.phase
  rw [row,reference,←Switch.Register.add,frame]
  have d : offset m u+e+wait e=tick (shift m u) := by
    rw [offset,shift,wait,tick]
    cases u <;> simp [Rise.pulse,Pivot.period] <;> omega
  rw [d]

theorem locked (p : Pins x i e u z) (h : Setup m i e) (g : Pivot.Edge x)
    (d : z≠u) : Pair.Script.Cap (row x e) (shift m u) m (i-1) := by
  refine ⟨ready p h g,h.gap,?_⟩
  rw [←original h]
  exact (p.diff h d).later _

theorem openSide (p : Pins x i e u u) (h : Setup m i e) :
    Shared (i-1) (row x e) (frame seed (shift m u)) := by
  rw [←original h]
  apply Switch.Register.Shared.after
  intro j l
  by_cases f : j=i-1
  · rw [f,p.second,(h.ref u).2.2]
  exact p.share h _ (by omega)

end Rule30.WriteChain.Select.Bank.Vote.Rise.Offset.Stop.Delay.Relay
