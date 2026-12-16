import Rule30.CopperGuardBatchAlarm

/-!
Paired contact rows differ at exactly one physical site. A diagnostic
change there switches the entire later space-time history, including
the station. These comparisons are not steps of the simulation.
-/
namespace Rule30.Copper.GuardBatch
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age body)

open GuardFork (Socket)
open Queue.Fast (Clock)
open Queue.Tower.Sentry
open Ruler (frame)

def scene (s n j : Nat) (b : Bool) := run (initialRow s n j b) (socket s n).tick
def edited (s n j : Nat) (b : Bool) (t : Nat) :=
  let q := socket s n
  if t<q.tick then run (initialRow s n j b) t
  else run (Copper.flip (scene s n j b) q.origin) (t-q.tick)

variable (s n j : Nat)

theorem rayOrigin :
    (clock s n).tap (rank s n+1)-(socket s n).station+↑(socket s n).tick=
      (socket s n).origin := by
  change (socket s n).ray-_+_=_
  have := (socket s n).position
  have := (socket s n).place
  omega

theorem west (a b : Nat) (u v : Bool) (i : Int) (h : i<(socket s n).origin) :
    scene s n a u i=scene s n b v i := by
  let d := i-↑(socket s n).tick+(socket s n).station
  have l : d<(socket s n).ray := by
    have e : (socket s n).ray-(socket s n).station+↑(socket s n).tick=
      (socket s n).origin := rayOrigin s n
    unfold d;omega
  have f (z : Nat) (c : Bool) : scene s n z c i =
      frame (seed s n (input s n z c)) (socket s n).tick d := by
    rw [←physical,frame,show d-(socket s n).station+↑(socket s n).tick=i by unfold d;omega]
    rfl
  rw [f,f,seed,seed]
  exact (Copper.lower _ _ _ _ _ l).trans (Copper.lower _ _ _ _ _ l).symm

variable (h : j≤s)
include h

theorem east (i : Int) (l : (socket s n).ray<i) :
    seed s n (input s n j true) i=seed s n (input s n j false) i := by
  rw [above _ _ _ _ (Int.le_of_lt l),above _ _ _ _ (Int.le_of_lt l),
    original,original,skew _ _ _ h]
  exact (clock s n).periodic _ _ _ _ l

theorem only (i : Int) (l : i≠(socket s n).origin) :
    scene s n j true i=scene s n j false i := by
  rcases Int.lt_or_gt_of_ne l with a|a
  · exact west _ _ _ _ _ _ _ a
  have z : (socket s n).station+(socket s n).origin=(socket s n).port+31 :=
    (socket s n).place
  rw [scene,scene,installed,installed,startRow,startRow,Copper.translate,Copper.translate]
  let d := (socket s n).station+i-↑(socket s n).tick
  have g : (socket s n).ray+1≤d := by have := (socket s n).position;unfold d;omega
  have f := Ruler.same (a:=(socket s n).ray+1) (fun k a => east s n j h k (by omega))
    (socket s n).tick d g
  rw [frame,frame,show d+↑(socket s n).tick=(socket s n).station+i by unfold d;omega] at f
  exact f

theorem switch (b : Bool) :
    Copper.flip (scene s n j b) (socket s n).origin=scene s n j (!b) := by
  funext i
  rw [Copper.flip]
  split
  · rename_i a
    rw [a,scene,scene,capture _ _ _ _ h,capture _ _ _ _ h]
  rename_i a
  cases b
  · exact (only s n j h i a).symm
  exact only s n j h i a

theorem replay (b : Bool) (t : Nat) (a : (socket s n).tick≤t) :
    edited s n j b t=run (initialRow s n j (!b)) t := by
  simp only [edited,if_neg (Nat.not_lt.mpr a)]
  rw [switch _ _ _ h,scene,←run_add,Nat.add_sub_of_le a]

theorem veto (t : Nat) : ¬Watched.alarm.fires (edited s n j false t) := by
  by_cases a : t<(socket s n).tick
  · simp only [edited,if_pos a]
    exact silent _ _ _ h _ _ (by unfold Socket.due;omega)
  rw [replay _ _ _ h _ _ (by omega)]
  exact never _ _ _ h t

theorem ignite :
    Watched.alarm.fires (edited s n j true (socket s n).due) ∧
      ∀ t<(socket s n).due, ¬Watched.alarm.fires (edited s n j true t) := by
  constructor
  · rw [replay _ _ _ h _ _ (by unfold Socket.due;omega)]
    exact (report s n j h).1
  intro t l
  by_cases a : t<(socket s n).tick
  · simp only [edited,if_pos a]
    exact never _ _ _ h _
  rw [replay _ _ _ h _ _ (by omega)]
  exact (report s n j h).2 t l

end Rule30.Copper.GuardBatch
