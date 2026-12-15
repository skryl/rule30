import Rule30.HiddenTileOakRun

/-! Each generated mark removes three highs from the common
period-101 segment. This interval works for arbitrary future
cards and arbitrary eastern material. -/
namespace Rule30.HiddenTile.Oak
open Two.Feedback.Five
open Rotor.Front.Pair.Compass (stock)
open Routing.Op (LeftEq)
open Fir (view)
open Ash (period probe sample)

def station : Int := -8720
def wave (b : Bool) (t : Nat) :=
  if t<53 then sample (!b) t else stock (15+t) (probe 1-↑t)
def Signals (r : Nat → Row) (b : Nat → Bool) : Prop :=
  ∀k t,t≤121714 → r (period*k+12967+t) station=wave (b k) t

def East (m : Menu) (k : Nat) (x : Row) (b : Bool) :=
  LeftEq x (drive.make (ground m (k+1))) ∧ x 0=(!b) ∧ x 1=true

variable {x y : Row} {m : Menu} {s b : Bool} {k i t : Nat}

theorem East.returned (g : East m k x b) :
    Ready m (k+1) (drive.exit x) ∧ drive.exit x 0=b := by
  obtain ⟨_,a,h,_⟩ := drive.send g.1 g.2.2
  rw [action,g.2.1,Bool.not_not] at h
  exact ⟨a,h⟩

theorem East.armed (g : East m k x b) : Rearm.Armed (view x (-Rearm.pin 1)) 1 := by
  have a : LeftEq x (Rearm.tile (Ash.command true) (ground m (k+1))) := g.1
  have z := (Rearm.tile.load a g.2.2).1
  have f : Rearm.align x (Ash.command true)=view x (-Rearm.pin 1) := by
    funext i
    exact congrArg x (Int.add_comm i _)
  rw [f] at z
  exact z

theorem East.wave (g : East m k x b) (l : t≤121714) :
    run x t (-23)=Oak.wave b t := by
  have v : view x (-Rearm.pin 1) (Rearm.pin 1)=(!b) := by
    rw [view,show -Rearm.pin 1+Rearm.pin 1=0 by omega,g.2.1]
  have e : run (view x (-Rearm.pin 1)) t (probe 1)=run x t (-23) := by
    rw [Fir.view_run,view,show -Rearm.pin 1+probe 1= -23 by unfold probe;omega]
  rw [←e,Oak.wave]
  split
  · rw [Ash.scanned g.armed.feed (by assumption),v]
  exact Ash.passed g.armed.feed v (by unfold Rearm.elapsed;split <;> omega)
    (by unfold probe Rearm.pin Rearm.stop;omega)

theorem Ready.signals (g : Ready m 0 x) : Signals (run x) (fun i => state m (x 0) (i+1)) := by
  intro k t l
  have a : East m k (out (gate x k)) ((m k).use (gate x k 0)) := (g.live k).emit
  have p := a.wave l
  rw [out_eq,gate,Fir.view_run,view,←run_add,←run_add] at p
  dsimp only
  rw [Nat.add_assoc,state,←g.selector]
  exact p

theorem Ready.pulse (g : Ready m 0 x) (k : Nat) :
    marked x k ↔ run x (period*k+13011) station=false := by
  have v := g.signals k 44 (by decide)
  rw [show period*k+12967+44=period*k+13011 by omega,wave,if_pos (by decide),sample,
    if_pos (by decide)] at v
  rw [v,g.event]
  simp

end Rule30.HiddenTile.Oak
