import Rule30.HiddenTileIvyBreak
import Rule30.HiddenTileIvyPrimitive

/-! A concrete finite installation with the same primitive
period in two successive regimes. A generated-child veto shifts
the transition by exactly one period. -/
namespace Rule30.HiddenTile.Ivy
open Willow (Slot)
open Twig (Strike input)

def Exact (r : Nat → Row) (n : Nat) :=
  Cyclic r n period ∧ ∀s p,Cyclic r s p → period ∣ p

def Switch (r : Nat → Row) (u : Nat) :=
  (∀t,broken r t ↔ t=u ∨ t=u+34) ∧
  (∀t,t<u → r (t+period) 0=r t 0) ∧
  r (u+period) 0≠r u 0 ∧ Exact r (u+35)

variable {r : Nat → Row} {x : Row} {u d j : Nat}

theorem switch_at (b : ∀t,broken r t ↔ t=u ∨ t=u+34)
    (h : ∀s p,Cyclic r s p → period ∣ p) : Switch r u := by
  refine ⟨b,?_,(b u).mpr (Or.inl rfl),?_,h⟩
  · intro t l
    apply Decidable.byContradiction
    change ¬broken r t
    rw [b]
    omega
  intro t l
  apply Decidable.byContradiction
  change ¬broken r t
  rw [b]
  omega

namespace Alternate

theorem stable (g : Ready x program 0) : Exact (run x) 0 :=
  ⟨fun t _ => (quiet g).1 t,fun _ _ => g.primitive⟩

theorem switch (g : Ready x program 1) : Switch (run x) 24483 :=
  switch_at (first g) (fun _ _ => g.primitive)

theorem later (g : Ready x program 1) (v : Strike d j) :
    Switch (veto x 1 d j) (period+24483) :=
  switch_at (postponed g v)
    (fun _ _ => g.editedPrimitive ((occupiedAt g 1).mpr (by decide)) v)

theorem installation :
    ∃e : Encoding,(∀w,Ready (e.row w) program (input w)) ∧
      (let x := e.row [false,false]
       Exact (run x) 0 ∧ (∀k,¬occupied x k) ∧ (∀t,¬fires (run x) 0 t)) ∧
      (let x := e.row [false,true]
       (∀k,occupied x k ↔ 0<k) ∧ Switch (run x) 24483 ∧
       ∀d j,Strike d j → Switch (veto x 1 d j) (period+24483) ∧
        ∀k,0<k → ∀u,(fires (veto x k d j) 0 (anchor (k+1+u)+18) ↔
          run x (194945*k) 16863=true)) := by
  obtain ⟨e,g⟩ := stationary (f:=program) (n:=0) (p:=1) ⟨by decide,fun _ _ => rfl⟩
  have l : Ready (e.row [false,false]) program 0 := g _
  have h : Ready (e.row [false,true]) program 1 := g _
  exact ⟨e,g,⟨stable l,(quiet l).2⟩,occupiedAt h,switch h,
    fun _ _ v => ⟨later h v,fun _ a => rearm h a v⟩⟩

end Alternate
end Rule30.HiddenTile.Ivy
