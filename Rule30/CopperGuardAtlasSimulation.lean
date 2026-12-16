import Rule30.CopperGuardAtlasOrbit

/-!
A single simulation relation for this fixed program, covering
all finite truth tables and all arities. The relation uses
the actual binary launch parse even before the first step.
-/
namespace Rule30.Copper.GuardAtlas
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Weave (Machine start input letter cost stream middle slot)
open Track (machine)
open Queue.Flare.Focus.Path (live)
open GuardTrack (table source atCommand size chosen)
set_option maxRecDepth 8192

open GuardDuet (Board)
open Watched.Control.Motion.Duet (Map State second compute)
open Watched.Control.Motion.Duet renaming first → primary

def Rel (s : CTS.Config (source P)) (z : Row) :=
  ∃ (f : Word → Bool) (x : Word) (i : Nat),active f x i ∧ s=actual f x i ∧
    z=run (row f x) (time f x i) ∧ ∀ j v,parsed f x i z j v ↔ i=j ∧ v=s.tape

variable (f : Word → Bool) (x : Word)
variable {s : CTS.Config (source P)} {z : Row}

theorem related {i : Nat} (q : active f x i) :
    Rel (actual f x i) (run (row f x) (time f x i)) :=
  ⟨f,x,i,q,rfl,rfl,unique f x i q⟩

theorem within (q : f x=true) (i : Nat) (e : active f x i) :
    time f x i<due f x := by
  have t := completion f x q
  rcases Nat.lt_trichotomy i (endAt f x) with c|c|c
  · have g : date f x i<date f x (endAt f x) :=
      (board f x).orderedAt (empty _ _ q).1 c
    unfold time at *
    omega
  · rw [c];exact t
  exact (e _ c (empty _ _ q).2).elim

theorem ends (r : Rel s z) (q : CTS.halted s) : Watched.alarm.eventually z := by
  obtain ⟨g,v,i,m,rfl,rfl,_⟩ := r
  have e := (accepts g v).mp ⟨i,q⟩
  refine ⟨due g v-time g v i,?_⟩
  rw [←run_add,Nat.add_sub_of_le (Nat.le_of_lt (within _ _ e i m))]
  exact (report g v e).1

theorem advances (r : Rel s z) (q : ¬CTS.halted s) :
    ∃ k : Nat,0<k ∧ Rel (CTS.next s) (run z k) ∧
      ∀ t,t<k → ¬Watched.alarm.fires (run z t) := by
  obtain ⟨g,v,i,m,rfl,rfl,_⟩ := r
  have a : active g v (i+1) := by
    intro k y
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ y) with rfl|k
    · exact q
    exact m _ k
  have b : date g v i<date g v (i+1) :=
    (board g v).orderedAt a (Nat.lt_succ_self _)
  have c : date g v 0<date g v (i+1) :=
    (board g v).orderedAt a (show 0<i+1 by omega)
  have e : time g v i<time g v (i+1) := by unfold time;omega
  refine ⟨time g v (i+1)-time g v i,by omega,?_,?_⟩
  · rw [←run_add,Nat.add_sub_of_le (Nat.le_of_lt e)]
    have t := related g v a
    rw [actual,atCommand,Queue.Flare.Focus.Path.successor] at t
    exact t
  intro t y
  rw [←run_add]
  cases j : g v
  · exact quiet _ _ j _
  have := within g v j _ a
  exact prior _ _ _ (by omega)

def simulation := (⟨Rel,ends,advances⟩ :
  Simulation (@CTS.next (source P)) CTS.halted Watched.alarm)

theorem begins : simulation.Rel (CTS.initial (source P) (bootTape f x)) (row f x) := by
  have g := related f x (i:=0) (fun _ e => (Nat.not_lt_zero _ e).elim)
  rw [time,Nat.sub_self,run] at g
  exact g

end Rule30.Copper.GuardAtlas
