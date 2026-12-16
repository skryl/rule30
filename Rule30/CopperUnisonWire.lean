import Rule30.CopperUnisonTime

/-! The same moving rank at the two real launches and later at the fixed point of contact. No decision input enters through the northwest boundary. -/
namespace Rule30.Copper.Unison
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass
open Queue.Binary (age body parse elapsed Move)
open Queue.Fast (Clock shape)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Tower.Sentry.Canal hiding extra
open Pulse (Word)
open Ruler (frame)
open Track.Latch.Pair (payload)
open GuardFork (Socket)
open Chant (program seedTape)
open Track (Triple High)
open Track.Latch (Emitter)
set_option Elab.async false
set_option maxRecDepth 4096

def ray (q : Socket) (t : Nat) := q.ray-Chant.base q+↑t

theorem onRay (q : Socket) (u : Word) (t : Nat) :
    run (Chant.board q u) (q.period*t) (ray q (q.period*t))=measure q u t := by
  change frame (Chant.board q u) (q.period*t) (q.ray-Chant.base q)=_
  have a : ∀i≥q.ray,Chant.seed q u i=q.clock.row (q.entry u) i := Chant.rail q u
  rw [Chant.physical,Ruler.same a _ _ (Int.le_refl q.ray)]
  change frame (q.clock.row (q.entry u)) (q.clock.P*t) q.ray=_
  rw [←q.clock.add];rfl

theorem atLaunch (q : Socket) (u : Word) :
    Chant.atSite q u q.command=ray q (q.time u q.command) := by
  rw [Chant.atSite,Chant.tap q u (Nat.le_refl _)]
  rfl

theorem atPort (q : Socket) : ray q q.tick=Chant.port q := by
  have h := Chant.pos q
  unfold Chant.stationAt ray at *
  omega

theorem readPort (q : Socket) (u : Word) :
    run (Chant.board q u) q.tick (Chant.port q)=measure q u q.elapsed := by
  rw [←atPort]
  exact onRay q u q.elapsed

variable (P : Word) (n : Nat)

theorem atStart (b : Bool) :
    let q := rig P n
    Chant.raw q (tape b) (K n)=b := by
  dsimp only
  have h : K n=(rig P n).command := rfl
  rw [Chant.raw,h,atLaunch,Socket.time,onRay,←h]
  have s : (rig P n).strobe (tape b) (K n)=first n b := strobe P n (delay P n) b
  rw [s]
  exact mark P n (delay P n) b

theorem contact (b : Bool) :
    let q := rig P n
    run (row P n b) q.tick (Chant.port q)=b := by
  dsimp only
  rw [row,readPort,duration]
  cases b
  · exact (setting P n).2.2.1
  exact (setting P n).2.2.2

theorem heard :
    Watched.Control.First (row P n true) (Chant.due (rig P n)) :=
  Chant.first (rig P n) (tape true) (contact P n true)

theorem never (t : Nat) : ¬Watched.alarm.fires (run (row P n false) t) :=
  Chant.silent (rig P n) (tape false) (contact P n false) t

theorem criterion (b : Bool) :
    Watched.alarm.eventually (row P n b) ↔ b=true := by
  cases b
  · exact iff_of_false (fun ⟨t,h⟩ => never P n t h) (by decide)
  exact iff_of_true ⟨_,(heard P n).1⟩ rfl

end Rule30.Copper.Unison
