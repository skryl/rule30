import Rule30.CopperChantClock

/-! One high is converted into a first westward packet. Changing the initial age by a single dyadic rank complements exactly one cell in the entire contact row. -/
namespace Rule30.Copper.Chant
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass
open Queue.Binary (age body parse elapsed Move)
open Queue.Fast (Clock shape)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Tower.Sentry.Canal
open Pulse (Word)
open Ruler (frame)
open Track.Latch.Pair (payload)
open GuardFork (Socket)
set_option Elab.async false
set_option maxRecDepth 4096
open CopperGuard.Two (hitAt)
variable (q : Socket) (u : Word)

theorem trigger :
    run (seed q u) (q.tick+1) (stationAt q+31)=
      (!run (board q u) q.tick (port q)) := by
  rw [board,translate,pos]
  exact (ready q u).tick.2

theorem first (e : run (board q u) q.tick (port q)=true) :
    Watched.Control.First (board q u) (due q) := by
  have p := panel q u
  have v := trigger q u
  rw [e] at v
  have f := (announce p (clean p.1 (reserved q)) v).1
  exact ⟨(hitAt ..).mpr f.1,fun i h a => f.2 i h ((hitAt ..).mp a)⟩

theorem silent (e : run (board q u) q.tick (port q)=false) (t : Nat) :
    ¬Watched.alarm.fires (run (board q u) t) := by
  have p := panel q u
  have v := trigger q u
  rw [e] at v
  intro h
  have g := (hitAt _ _ _).mp h
  by_cases l : t<q.tick+1
  · obtain ⟨_,_,_,a⟩ := clean p.1 (reserved q)
    exact a t l g
  rw [show t=q.tick+1+(t-(q.tick+1)) by omega,run_add] at g
  exact (p.block v).1 _ _ g

theorem exchange {v : Word} (e : age 0 v=age 0 u+2^(q.command+1)) :
    Copper.flip (run (board q u) q.tick) (port q)=run (board q v) q.tick := by
  have z : Rightmost (frame (seed q v) q.tick) (frame (seed q u) q.tick) q.ray := by
    apply Ruler.front
    have a := q.clock.front (q.entry u) (q.command+1)
    have s (i : Int) (h : q.ray≤i) :
        seed q v i=q.clock.row (q.entry u+2^(q.command+1)) i := by
      rw [rail _ _ _ h,Socket.original,Socket.entry,Socket.entry,e,←Nat.add_assoc]
    refine ⟨?_,fun i h => ?_⟩
    · rw [s _ (Int.le_refl _),rail _ _ _ (Int.le_refl _)]
      exact a.1
    rw [s _ (Int.le_of_lt h),rail _ _ _ (Int.le_of_lt h)]
    exact a.2 _ h
  funext i
  rw [Copper.flip]
  let j := base q+i-↑q.tick
  have f (w : Word) : run (board q w) q.tick i=frame (seed q w) q.tick j := by
    rw [board,translate,frame,show j+↑q.tick=base q+i by unfold j;omega]
  have a := pos q
  unfold stationAt at a
  rw [f,f]
  split
  · rename_i h
    rw [show j=q.ray by unfold j;omega]
    exact (Bool.eq_not_of_ne z.1).symm
  rename_i h
  by_cases l : j<q.ray
  · rw [below _ _ _ l,below _ _ _ l]
  exact (z.2 _ (by unfold j at *;omega)).symm

end Rule30.Copper.Chant
