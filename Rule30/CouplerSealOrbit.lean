import Rule30.CouplerSealYard

/-! For the Current family, intersections of whole orbits
up to translations force equality of the two origins, the two
ticks and the two spatial coordinates. -/
namespace Rule30.Coupler.Seal
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass hiding bit east
open Queue (launch)
open Queue.Fast (Clock)
open Queue.Flare (Base bit)
open QueueVeto.FuseLine (live pulse First)
open Return (prog)
open Beacon (Fires)
open Current (yard setup encode clock epoch boot offset)
open QueueVeto.FuseLine (path front ribbon)
open Queue.Flare (center phase same)
open Queue.Flare.Mill (slide slideRun)
open Center.Reverse (word short)
open Ruler (frame)
set_option maxHeartbeats 410000
set_option maxRecDepth 6200
set_option Elab.async false
open Queue.Fast (raw)
open Queue.Flare.Focus (rawOrigin power room orderOf)
open Chorus (east led)

variable {P Q : Word} {x : Row} {t v : Nat} {z s : Int}

theorem unshift (h : Initial (slide x z) s) : Initial x (s+z) := by
  refine ⟨⟨?_,h.1.2⟩,?_⟩
  · intro i hi
    have a := h.1.1 (i-z) (by omega)
    rw [slide,Int.sub_add_cancel,show i-z-s=i-(s+z) by omega] at a
    exact a
  rw [show s+z+1=s+1+z by omega]
  exact h.2

theorem undo (h : run (yard P) t=slide (run (yard Q) (v+t)) z) :
    P=Q ∧ v=0 ∧ z=0 := by
  rw [run_add,←slideRun] at h
  have g : yard P=slide (run (yard Q) v) z := by
    apply Classical.byContradiction
    intro n
    apply run_ne_of_bounded (r:=max (east P) (east Q+↑v-z)) n _ t h
    intro i hi
    have a := (Pulse.dark (beyond Q) v).2 (i+z-↑v) (by omega)
    rw [frame,Int.sub_add_cancel] at a
    rw [beyond P _ (by omega),slide,a]
  have a := start P
  rw [g] at a
  obtain ⟨f,e⟩ := only (Current.openPin Q) (unshift a)
  have b : z=0 := by omega
  rw [f,run,b,show slide (yard Q) 0=yard Q by funext i;simp [slide]] at g
  exact ⟨distinguish g,f,b⟩

theorem orbit (h : run (yard P) t=slide (run (yard Q) v) z) :
    P=Q ∧ t=v ∧ z=0 := by
  by_cases l : t≤v
  · rw [←Nat.sub_add_cancel l] at h
    obtain ⟨e,f,g⟩ := undo h
    exact ⟨e,by omega,g⟩
  have r : run (yard Q) v=slide (run (yard P) (t-v+v)) (-z) := by
    rw [Nat.sub_add_cancel (by omega),h]
    funext i
    simp [slide,show i+ -z+z=i by omega]
  obtain ⟨e,f,g⟩ := undo r
  exact ⟨e.symm,by omega,by omega⟩

end Rule30.Coupler.Seal
