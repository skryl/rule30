import Rule30.HiddenTileIvyTape

/-! Turn an all-time literal row detector into the repository simulation
invariant for a family of cyclic-tag inputs. Every individual deletion is
accounted for and every intervening tick is quiet on a nonempty source. -/
namespace Rule30.TagRelay.Apex
open HiddenTile.Ivy.Fifo (config line)
set_option Elab.async false

structure Clocked (p : CTS.Program) (d : Detector) (T k : Nat)
    {I : Type} (inputs : I → List Bool) (prepared : Row → I → Prop) : Prop where
  delay : k<T
  alarm : ∀{x i},prepared x i → ∀t,d.fires (run x t) ↔
    ∃n,t=T*n+k ∧ line p (inputs i) n=[]

namespace Clocked

variable {p : CTS.Program} {d : Detector} {T k : Nat} {I : Type}
  {inputs : I → List Bool} {prepared : Row → I → Prop}
  {x : Row} {i : I}

theorem interval (g : Clocked p d T k inputs prepared) (h : prepared x i) (n j : Nat)
    (l : j<T) :
    d.fires (run x (T*n+j)) ↔ j=k ∧ line p (inputs i) n=[] := by
  rw [g.alarm h]
  constructor
  · rintro ⟨m,e,b⟩
    have z := g.delay
    have a : m=n := by
      by_cases r : m<n
      · have v := Nat.mul_le_mul_left T (show m+1≤n by omega)
        rw [Nat.mul_succ] at v
        omega
      by_cases u : n<m
      · have v := Nat.mul_le_mul_left T (show n+1≤m by omega)
        rw [Nat.mul_succ] at v
        omega
      omega
    subst m
    exact ⟨by omega,b⟩
  rintro ⟨rfl,b⟩
  exact ⟨n,rfl,b⟩

def simulation (g : Clocked p d T k inputs prepared) :
    Simulation (@CTS.next p) CTS.halted d where
  Rel c y := ∃x i n,prepared x i ∧ c=config p (inputs i) n ∧ y=run x (T*n)
  finish := by
    rintro _ _ ⟨x,i,n,h,rfl,rfl⟩ e
    refine ⟨k,?_⟩
    rw [←run_add]
    exact (g.interval h n k g.delay).mpr ⟨rfl,e⟩
  advance := by
    rintro _ _ ⟨x,i,n,h,rfl,rfl⟩ e
    refine ⟨T,by have := g.delay;omega,⟨x,i,n+1,h,(config.succ _ _ _).symm,?_⟩,?_⟩
    · rw [←run_add,Nat.mul_succ]
    intro j l a
    rw [←run_add] at a
    exact e ((g.interval h n j l).mp a).2

theorem visit (g : Clocked p d T k inputs prepared) (h : prepared x i) (n : Nat) :
    g.simulation.Rel (config p (inputs i) n) (run x (T*n)) := ⟨x,i,n,h,rfl,rfl⟩

theorem starts (g : Clocked p d T k inputs prepared) (h : prepared x i) :
    g.simulation.Rel (CTS.initial p (inputs i)) x := g.visit h 0

theorem correct (g : Clocked p d T k inputs prepared) (h : prepared x i) :
    Halts CTS.next CTS.halted (CTS.initial p (inputs i)) ↔ d.eventually x :=
  g.simulation.correct (g.starts h)

end Clocked
end Rule30.TagRelay.Apex
