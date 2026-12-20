import Rule30.GridRevisitPhaseForkWakeHalf

/-!
The idle part of the receiving clock is aligned to a fixed nominal
date. Its initial 269 cells depend only on that date. No bit of the
unknown delay, parity or wake data enters the installation.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Half
open HiddenFollow.Phase HiddenTile
open Ruler (frame)
open Fetch (Idle Signal)
set_option exponentiation.threshold 400

def offset (t : Nat) := (68-t%68)%68
def Guard (x : Row) (j : Int) (t : Nat) :=
  Strip x (j-269) 269 (layer (offset t))
def Placed (x : Row) (j : Int) (p t : Nat) :=
  Plate x j p false ∧ Guard x (j-3261) (t+2438)

variable {x : Row} {j : Int} {p t k : Nat} {d : Bool}

theorem Guard.wait (g : Guard x j t) (h : Idle x j p t) (l : (p+t)%34=18) :
    Strip (frame x t) (j-269) 269 plate ∧
    LampStop.Octave.Half.Band.Idle (fun i => clock (offset t+i)) x (j-269) t := by
  have e : LampStop.Octave.Half.Band.Idle (fun i => drive (offset t+i)) x j t := by
    intro i b
    exact (h i b).rephase (q:=18+(offset t+i)) (by unfold offset;omega)
  have step (i : Nat) :
      layer (offset t+i)<2^269 ∧ eff (layer (offset t+i))=clock (offset t+i) ∧
      ∀q : Fin 4,eff q.val=drive (offset t+i) →
        tick (2^269*q.val+layer (offset t+i))%2^269=layer (offset t+(i+1)) := by
    rw [←Nat.add_assoc]
    exact stable _
  obtain ⟨s,v⟩ := LampStop.Octave.Half.Band.idle (vAt:=fun i => layer (offset t+i))
      (by decide) step g e
  rw [layer,show (offset t+t)%68=0 by unfold offset;omega] at s
  exact ⟨s,v⟩

theorem Placed.ready (m : Placed x j p t) (h : Signal x j p (t+34*k) d) :
    Input (frame x (t+2438)) (j-3261) k d ∧
    Strip (frame x (t+2438)) (j-3261-269) 269 plate ∧
    LampStop.Octave.Half.Band.Idle (fun i => clock (offset (t+2438)+i))
      x (j-3261-269) (t+2438) := by
  obtain ⟨w,r⟩ := m.1.hide h
  have e : (p+10+(t+2438))%34=18 := by have := h.phase;omega
  rw [show t+34*k+2438=t+2438+34*k by omega,Ruler.add] at w
  refine ⟨⟨?_,w⟩,m.2.wait (p:=p+10) (fun i l => r i (by omega)) e⟩
  intro i l
  rw [←Ruler.add]
  exact (r _ (by omega)).rephase (by omega)

theorem Placed.run (m : Placed x j p t) (h : Signal x j p (t+34*k) d) :
    Full (frame x (t+2438)) (j-3530) (time k) (parity k) d d := by
  have v := m.ready h
  rw [show j-3530=j-3261-269 by omega]
  exact transfer v.2.1 v.1

theorem Placed.before (m : Placed x j p t) (h : Signal x j p (t+34*k) d) :
    LampStop.Octave.Half.Band.Idle (fun i => clock (offset (t+2438)+i))
      x (j-3530) (t+2438+time k) := by
  intro i l
  by_cases a : i<t+2438
  · rw [show j-3530=j-3261-269 by omega]
    exact (m.ready h).2.2 i a
  have z := (m.run h).1 (i-(t+2438)) (by omega)
  rw [←Ruler.add,Nat.add_sub_of_le (by omega)] at z
  unfold LampStop.Octave.Half.Band.Pair at z ⊢
  dsimp only
  rw [clock,show (offset (t+2438)+i)%68=(i-(t+2438))%68 by unfold offset;omega]
  exact z

end Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Half
