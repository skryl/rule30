import Rule30.CopperGuardThreadMovie

/-!
Exact one-contact behavior and causal diagnostic for an arbitrary
rail. Values are supplied only by unmodified Rule 30 evolution.
-/
namespace Rule30.Copper.GuardThread.Rail
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Queue.Binary (age body)
open Queue.Fast (Clock)
open Queue.Tower.Sentry
open Ruler (frame)
open GuardFork (Socket)

open Queue.Tower.Sentry.Canal (Lower hit)
open Queue.Tower.Sentry.Canal.Repetition (Failed)

variable (r : Rail) (w : Word)

def bit := run (r.seed w) r.socket.tick (r.socket.port+31)
def scene := run (r.row w) r.socket.tick
def cut : Int := 41*↑(GuardCompact.links r.socket.tick)
def edited (t : Nat) :=
  if t<r.socket.tick then run (r.row w) t else
    run (Copper.flip (r.scene w) r.origin) (t-r.socket.tick)

theorem capture : r.scene w r.origin=r.bit w :=
  GuardCompact.capture r.lodge w

theorem exactAlarm : Watched.alarm.eventually (r.row w) ↔ r.bit w=false :=
  GuardCompact.exactAlarm r.lodge w

theorem broken : Failed (run (r.row w)) 0 ↔ r.bit w=false :=
  GuardCompact.broken r.lodge w

theorem report (e : r.bit w=false) : Watched.Control.First (r.row w) r.due :=
  GuardCompact.report r.lodge w e

theorem quietForever (e : r.bit w=true) (t : Nat) :
    ¬Watched.alarm.fires (run (r.row w) t) := GuardCompact.quiet r.lodge w e t

theorem silent (t : Nat) (l : t<r.due) :
    ¬Watched.alarm.fires (run (r.row w) t) := by
  cases e : r.bit w
  · exact (r.report w e).2 _ l
  exact r.quietForever w e _

theorem uniform (t : Nat) (l : t≤r.due) :
    Lower (run (r.row w) t) 0 (GuardCompact.base r.lodge+t) := by
  have g : Lower (r.row w) 0 (GuardCompact.base r.lodge) := by
    rw [row,GuardCompact.installed]
    intro i
    rw [GuardCompact.start,Copper.place,
      show GuardCompact.station r.lodge+(0-↑i)=GuardCompact.station r.lodge-↑i
        by omega,GuardCompact.lower]
  exact Coupler.rhythm g t (fun i k a =>
    r.silent w _ (by omega) ((Canal.atZero _).mpr a))

theorem afterContact : r.due=r.socket.tick+(72+129*GuardCompact.links r.socket.tick) := rfl

theorem placed : Coupler.Panel (r.scene w) r.cut := by
  have g : Coupler.Panel (run (r.seed w) r.socket.tick) r.socket.port := r.fit _
  have e : GuardCompact.station r.lodge+r.cut=r.socket.port := Int.sub_add_cancel _ _
  rw [scene,row,GuardCompact.installed,GuardCompact.start]
  constructor
  · intro i
    rw [Copper.translate,show GuardCompact.station r.lodge+(r.cut-↑i)=r.socket.port-↑i by omega]
    exact g.1 i
  intro i l
  rw [Copper.translate,show GuardCompact.station r.lodge+(r.cut+1+↑i)=r.socket.port+1+↑i by omega]
  exact g.2 _ l

theorem changed :
    let x := Copper.flip (r.scene w) r.origin
    Coupler.Panel x r.cut ∧ x (r.cut+31)=(!r.bit w) := by
  have a : r.origin=r.cut+31 := rfl
  constructor
  · apply (r.placed w).free
    intro i l
    rw [Copper.flip,if_neg (by omega)]
  dsimp only
  rw [←a,Copper.flip,if_pos rfl,r.capture]

theorem veto (e : r.bit w=false) (t : Nat) : ¬Watched.alarm.fires (r.edited w t) := by
  rw [edited]
  split
  · rename_i l
    exact r.silent w _ (by rw [r.afterContact];omega)
  obtain ⟨p,a⟩ := r.changed w
  rw [e] at a
  have g := (p.block a).1 (GuardCompact.links r.socket.tick) (t-r.socket.tick)
  rw [cut,Int.sub_self] at g
  exact fun x => g ((Canal.atZero _).mp x)

theorem ignite (e : r.bit w=true) :
    Watched.alarm.fires (r.edited w r.due) ∧
      ∀ t<r.due, ¬Watched.alarm.fires (r.edited w t) := by
  obtain ⟨p,a⟩ := r.changed w
  rw [e] at a
  have g := (p.send a (GuardCompact.links r.socket.tick)).1
  rw [cut,Int.sub_self] at g
  rw [r.afterContact]
  constructor
  · rw [edited,if_neg (by omega),Nat.add_sub_cancel_left]
    exact (Canal.atZero _).mpr g.1
  intro t l
  rw [edited]
  split
  · exact r.quietForever _ e _
  exact fun v => g.2 _ (by omega) ((Canal.atZero _).mp v)

theorem eastern {u : Word} (i : Nat) (l : i≤r.K+1) (e : age 0 w=age 0 u+2^i)
    (t : Nat) : Rightmost (run (r.row w) t) (run (r.row u) t)
      (r.clock.tap i-r.station+↑t) := by
  have g := r.east w i l e
  apply Rightmost.after
  rw [row,row,GuardCompact.installed,GuardCompact.installed,
    GuardCompact.start,GuardCompact.start]
  constructor
  · rw [Copper.place,Copper.place,show GuardCompact.station r.lodge+
      (r.clock.tap i-r.station)=r.clock.tap i by unfold station;omega]
    exact g.1
  intro j a
  rw [Copper.place,Copper.place]
  exact g.2 _ (by unfold station at a;omega)

end Rule30.Copper.GuardThread.Rail
