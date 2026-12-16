import Rule30.CopperGuardTrackAlarm

/-!
One relation for an entire fixed eight-phase program. It
includes unabridged parsing of the current tape, even at
tick zero. There is no bound on the live sequence of moves.
-/
namespace Rule30.Copper.GuardTrack
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Weave (Machine start input letter cost stream middle slot)
open Track (machine)
open Queue.Flare.Focus.Path (live)
set_option maxRecDepth 8192

open GuardDuet (Board)
open Watched.Control.Motion.Duet (Map State second compute)
open Watched.Control.Motion.Duet renaming first → primary

def Rel (P : Word) (x : CTS.Config (source P)) (z : Row) :=
  ∃ (d : Driver) (w : Word) (h s : Nat) (a : 10≤h) (l : w.length=size h) (i : Nat),
    TrackSignal.Anchor P s ∧ liveAt P w i ∧ x=atCommand P w i ∧
    z=run (boot d P w a l) (time d P w a i) ∧
    ∀ j v,parsed d P w a i z j v ↔ i=j ∧ v=x.tape

variable (d : Driver) (P w : Word) {h s : Nat} (a : 10≤h) (l : w.length=size h)

theorem related (A : TrackSignal.Anchor P s) {i : Nat} (q : liveAt P w i) :
    Rel P (atCommand P w i) (run (boot d P w a l) (time d P w a i)) :=
  ⟨d,w,h,s,a,l,i,A,q,rfl,rfl,unique d P w a l i q⟩

theorem within (a : 10≤h) (l : w.length=size h) (q : chosen w h=false)
    (i : Nat) (e : liveAt P w i) : time d P w a i<due d P w a := by
  have t := (exhausted d P w a l q).2.1
  rcases Nat.lt_trichotomy i (finish P w h) with c|c|c
  · have f : date d P w a i<date d P w a (finish P w h) :=
      (rig d P w a).orderedAt (forty _ _ l q).1 c
    unfold time at *
    omega
  · rw [c];exact t
  exact (e _ c (forty _ _ l q).2).elim

variable {P} {x : CTS.Config (source P)} {z : Row}

theorem ends (r : Rel P x z) (q : CTS.halted x) : Watched.alarm.eventually z := by
  obtain ⟨f,v,n,k,u,b,i,A,m,rfl,rfl,_⟩ := r
  have e := (exactStop _ _ A b).mp ⟨i,q⟩
  refine ⟨due f P v u-time f P v u i,?_⟩
  rw [←run_add,Nat.add_sub_of_le (Nat.le_of_lt (within f P v u b e i m))]
  exact (reported f P v u b e).1

theorem advances (r : Rel P x z) (q : ¬CTS.halted x) :
    ∃ k : Nat,0<k ∧ Rel P (CTS.next x) (run z k) ∧
      ∀ t, t<k → ¬Watched.alarm.fires (run z t) := by
  obtain ⟨f,v,n,j,u,b,i,A,m,rfl,rfl,_⟩ := r
  have g : liveAt P v (i+1) := by
    intro k y
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ y) with rfl|k
    · exact q
    exact m _ k
  have a : date f P v u i<date f P v u (i+1) :=
    (rig f P v u).orderedAt g (Nat.lt_succ_self _)
  have c : date f P v u 0<date f P v u (i+1) :=
    (rig f P v u).orderedAt g (show 0<i+1 by omega)
  have e : time f P v u i<time f P v u (i+1) := by unfold time;omega
  refine ⟨time f P v u (i+1)-time f P v u i,by omega,?_,?_⟩
  · rw [←run_add,Nat.add_sub_of_le (Nat.le_of_lt e)]
    have t := related f P v u b A g
    rw [atCommand,Queue.Flare.Focus.Path.successor] at t
    exact t
  intro t y
  rw [←run_add]
  cases z : chosen v n
  · have := within f P v u b z _ g
    exact noEarly _ _ _ _ _ _ (by omega)
  exact silent _ _ _ _ _ z _

def simulation (P : Word) := (⟨Rel P,ends,advances⟩ :
  Simulation (@CTS.next (source P)) CTS.halted Watched.alarm)

theorem begins (a : 10≤h) (l : w.length=size h) (A : TrackSignal.Anchor P s) :
    (simulation P).Rel (CTS.initial (source P) (input w)) ((encoding d P).row w) := by
  rw [installed d P w a l]
  have g := related d P w a l A (i:=0) (fun _ e => (Nat.not_lt_zero _ e).elim)
  rw [time,Nat.sub_self,run] at g
  exact g

end Rule30.Copper.GuardTrack
