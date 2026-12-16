import Rule30.ForwardLoomTrioGates

/-! On a separate stationary receiver supplied with command bits,
both unclocked detectors and a sampled single cell report the latch. -/
namespace Rule30.ForwardLoom.Trio.Gates
open HiddenTile.Holly.Home.Nine
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin.Track (boundary)
open Spur (Bits)
set_option Elab.async false

variable {b : Bits} {x : Row} {P w : Word} (g : Ready x b)

def due (b : Bits) (t : Nat) := ∃k,t=stride*k+952 ∧ seen b k

include g in
theorem reported (t : Nat) :
    (found x t ↔ ∃k,t=stride*k+952 ∧ read b k=none) ∧
    (detector.fires (run x t) ↔ ∃k,t=stride*k+952 ∧ read b k=none) := by
  rw [Aligned.decode g,Aligned.detect g,and_self]
  constructor
  · rintro ⟨j,rfl,e⟩
    obtain ⟨k,rfl,h⟩ := (at_visit _ _).mp e
    exact ⟨k,by unfold anchor period stride;omega,h⟩
  rintro ⟨k,rfl,h⟩
  exact ⟨8*k,by unfold anchor period stride;omega,(at_visit _ _).mpr ⟨k,rfl,h⟩⟩

include g in
theorem level (k : Nat) : run x (stride*k+1438) sensor=false ↔ read b k=none := by
  rw [show stride*k+1438=anchor (8*k)+486 by unfold anchor period stride;omega,
    Aligned.hears g _ _ (by decide),computed,probe,heard]
  by_cases e : read b k=none
  · rw [if_pos ⟨(mark _).mpr ((alarm _).mpr e),rfl⟩]
    exact iff_of_true rfl e
  rw [if_neg (fun h => e ((alarm _).mp ((mark _).mp h.1)))]
  exact iff_of_false (by decide) e

variable (c : Clock P w b)
include c g

theorem physical (t : Nat) :
    (found x t ↔ due b t) ∧ (detector.fires (run x t) ↔ due b t) := by
  simp only [due,(reported g t).1,(reported g t).2,c.exact,iff_self,and_self]

theorem heartbeat (k : Nat) : run x (stride*k+1438) sensor=false ↔ seen b k :=
  (level g k).trans (c.exact k)

theorem first (k : Nat) (h : ∃i,k=i+20 ∧ triple b i) (l : ¬seen b k) :
    detector.fires (run x (stride*(k+1)+952)) ∧
    ∀t,t<stride*(k+1)+952 → ¬found x t ∧ ¬detector.fires (run x t) := by
  refine ⟨(reported g _).2.mpr ⟨_,rfl,((c.first k).mpr ⟨h,l⟩).1⟩,?_⟩
  intro t d
  rw [(physical g c t).1,(physical g c t).2,and_self]
  rintro ⟨j,e,i,a,v⟩
  unfold stride at d e
  exact l ⟨i,by omega,v⟩

theorem latch : (∃t, detector.fires (run x t)) ↔ Halts CTS.next CTS.halted (boundary P w) := by
  rw [←c.iff]
  constructor
  · rintro ⟨t,h⟩
    obtain ⟨k,_,e⟩ := (reported g t).2.mp h
    exact ⟨k,e⟩
  rintro ⟨k,h⟩
  exact ⟨_,(reported g _).2.mpr ⟨k,rfl,h⟩⟩

end Rule30.ForwardLoom.Trio.Gates
