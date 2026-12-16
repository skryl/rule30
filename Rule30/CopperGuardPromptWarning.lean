import Rule30.CopperGuardPromptExtent

/-!
The first exhaustion on this family is preceded by a train of
three generated high dequeues. The station completes a reading
inside all thirty of the last ordinary command intervals, using
the same physical row as the moving observation. This is temporal
coincidence and does not assert causal transmission from a tap.
-/
namespace Rule30.Copper.GuardPrompt
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Queue.Fast (Clock raw)
open Queue.Binary (age body)
open Queue.Flare (Base gate terminal Socket same inspect)
open Queue.Flare.Mill (slide slideRun)
open CTS (Program)
open Ruler (frame)
set_option maxRecDepth 8192
set_option Elab.async false
open Queue.Flare.Focus.Path (state live)
open Queue.Binary (elapsed Loaded Move parse)
open Queue.Flare.Focus (train)
open DoubleRelay.Bobbin
open GuardChime

open Track (Ends Triple Approaches)
open Track.Fixed (source)

theorem lead (P w : Word) (g : P≠[]) (a : Approaches P w)
    (h : Halts CTS.next CTS.halted (CTS.initial (Track.Shape.table P) (Weave.input w))) :
    ∃j, Ends (CTS.initial (Track.Shape.table P) (Weave.input w)) (j+30) ∧
      Triple (CTS.initial (Track.Shape.table P) (Weave.input w)) j := by
  rw [←Track.Shape.start] at h ⊢
  have p := List.length_pos_iff.mpr g
  obtain ⟨j,e⟩ := (a h).warning p
  exact ⟨j,(a.thirty p j).mp e,Track.warn_triple e⟩

variable (x y : Nat)

def startState := CTS.initial source (tape x y)
def aloud (j : Nat) := Contact (row x y) (atTime x y j) (atTime x y (j+1))
def high (j : Nat) := High source (reference y) j (atTime x y j) (row x y)

theorem approach (h : Halts CTS.next CTS.halted (startState x y)) :
    ∃j, Ends (startState x y) (j+30) ∧ Triple (startState x y) j := by
  rw [startState,show tape x y=Weave.input (data x y) from rfl] at h ⊢
  exact lead Track.Fixed.P (data x y) Track.Fixed.nonempty
    (Track.Fixed.approaches compare (start x y)) h

theorem lastThirty (h : Halts CTS.next CTS.halted (startState x y)) :
    ∃j, (tape x y).length+x+3≤j ∧ Ends (startState x y) (j+30) ∧
      high x y j ∧ high x y (j+10) ∧ high x y (j+20) ∧
      ∀k,j≤k → k<j+30 → active x y (k+1) ∧ aloud x y k := by
  obtain ⟨j,e,a,b,c⟩ := approach x y h
  have d := late x y j ((e _).mpr (Nat.le_refl _))
  have act (k : Nat) (l : k<j+30) : active x y (k+1) := live_to x y e l
  refine ⟨j,d,e,(light _ _ (act _ (by omega))).mpr a,(light _ _ (act _ (by omega))).mpr b,
    (light _ _ (act _ (by omega))).mpr c,?_⟩
  intro k u v
  exact ⟨act k v,(during _ _ (act k v) (by omega)).mpr h⟩

theorem synchronized :
    (∃j, (tape x y).length+x+3≤j ∧ active x y (j+1) ∧ high x y j ∧ aloud x y j) ↔
      Halts CTS.next CTS.halted (startState x y) := by
  constructor
  · rintro ⟨j,d,a,_,e⟩
    exact (during _ _ a (by omega)).mp e
  intro h
  obtain ⟨j,d,_,a,_,_,f⟩ := lastThirty x y h
  obtain ⟨g,l⟩ := f j (by omega) (by omega)
  exact ⟨j,d,g,a,l⟩

end Rule30.Copper.GuardPrompt
