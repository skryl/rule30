import Rule30.BobbinLoopRestore

/-!
The optional cross-check changes only the marker contact. The
ordinary initial rows choose that contact by one Rule 30 step.
All detector statements include all ticks, from the input onward.
-/
namespace Rule30.ForwardLoom.Bobbin.Loop
open HiddenTile.Ivy.Fifo (Word)
open HiddenTile.Ivy.Bud (Stored check)
open HiddenTile.Holly
open HiddenTile.Holly.Home
open HiddenTile.Holly.Home.Four
open HiddenTile.Holly.Home.Four.Station
open HiddenTile.Fir (view)
open Recurrent (frame frame_add)
open Rule30.Packet (Has evolve)
set_option Elab.async false
set_option maxRecDepth 5500
set_option maxHeartbeats 1400000
open HiddenTile.Ivy.Fifo (line)

variable {x : Row} {n : Nat}

theorem controlled (g : Station.Ready x repeatN n 3) (a b : Bool) (t : Nat) :
    detector.fires (run (bridge x a b) t) ↔ b=true ∧ ∃ j,t=6488+period*j := by
  rw [observe (backToRing b g a) (by decide)]
  cases b
  · simp [running]
  simp only [stopped,if_true,true_and,and_true,anchor]
  exact exists_congr fun _ => by omega

theorem alone (x : Row) (a : Bool) (j : Int) :
    bridge x a false j≠bridge x a true j ↔ j=2562 := by
  simp only [bridge,choose,Hub.replace]
  split <;> simp_all

theorem detectorAt (g : Station.Ready x repeatN n 3) (a : Bool) (t : Nat) :
    detector.fires (run (relay x a) t) ↔ a=true ∧ ∃ j,t=6489+period*j := by
  have h := backToRing a g a
  rw [autonomous g.round,fresh,←run_add] at h
  rw [observe h (by decide)]
  cases a
  · simp [running]
  simp only [stopped,if_true,true_and,and_true,anchor]
  exact exists_congr fun _ => by omega

theorem firing (a : Bool) (t : Nat) :
    detector.fires (run (initial a) t) ↔ a=true ∧ ∃ j,t=6489+period*j :=
  detectorAt (holds 0) a t

theorem exactStop (a : Bool) :
    (∃ k,line source (input 0 a) k=[]) ↔ detector.eventually (initial a) := by
  constructor
  · rintro ⟨k,h⟩
    exact ⟨6489,(firing _ _).mpr ⟨((branch _ _ _).mp h).1,0,rfl⟩⟩
  rintro ⟨t,h⟩
  exact ⟨_,(branch _ _ _).mpr ⟨((firing a t).mp h).1,Nat.le_refl _⟩⟩

theorem unedited (a : Bool) :
    run (initial a) 1=control a a ∧ pair (run (initial a) 1)=test 0 a := by
  have h := (holds 0).round
  change fresh (home 0) a=bridge (home 0) a a ∧ pair (fresh (home 0) a)=_
  rw [autonomous h,pair,(loaded h a).1,(loaded h a).2]
  exact ⟨rfl,rfl⟩

theorem again (k : Nat) :
    run (initial false) (1+period*(3*k))=row k false := by
  rw [run_add,(unedited false).1,control,bridge,normal (holds 0).round]
  exact unassisted _

theorem successive (k : Nat) :
    marker (run (initial false) (period*(3*k+1)))=Z ∧
    marker (run (initial false) (period*(3*k+2)))=Y ∧
    east (run (initial false) (period*(3*k+2)))=X ∧
    east (run (initial false) (period*(3*k+3)))=P ∧
    marker (run (initial false) (period*(3*k+3)+1))=Y := by
  have e (j : Nat) : run (initial false) (period*j)=early (orbit Tag.base (j+1)) := by
    rw [initial,plain (holds 0).round,home,early,early,orbit,orbit,←run_add,←run_add,←run_add]
    apply congrArg (run Tag.base)
    unfold period
    omega
  rw [run_add _ (period*(3*k+3)) 1,e,e,e]
  have z := Tag.baseReady.after (3*k+1+1)
  rw [(Station.cycle 0 k).2.2] at z
  have a := Tag.baseReady.after (3*k+2+1)
  rw [show 3*k+2+1=3*(k+1) by omega,(Station.cycle 0 (k+1)).1] at a
  have p := Tag.baseReady.after (3*k+3+1)
  rw [show 3*k+3+1=3*(k+1)+1 by omega,(Station.cycle 0 (k+1)).2.1] at p
  rw [show 3*k+2+1=3*(k+1) by omega]
  exact ⟨leads z.round,(overlap a.round).1,(overlap a.round).2,returns p.round⟩

end Rule30.ForwardLoom.Bobbin.Loop
