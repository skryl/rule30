import Rule30.CopperOctaveTime

/-! A late tap feeds an ordinary active-low Canal receiver. Early silence is independent of the eastern tape. Both the exact 01 report and the stopped clock give the same answer. -/
namespace Rule30.Copper.Octave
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
open Chant (program)
open Track.Latch.Silence (front_pick selected_at)
open Track (Triple High)
open Track.Latch (Emitter)
set_option Elab.async false
set_option maxRecDepth 4096

open CopperGuard.Two (hitAt)
open Repetition (Failed)
section
variable (q : Socket) (u : Word)

theorem measured :
    run (q.seed u) q.tick (q.port+31)=Unison.measure q u q.elapsed := by
  rw [←q.position]
  have a : ∀i≥q.ray,q.seed u i=q.clock.row (q.entry u) i := q.above u
  change frame (q.seed u) q.tick q.ray=_
  rw [Ruler.same a _ _ (Int.le_refl q.ray)]
  change frame (q.clock.row (q.entry u)) (q.clock.P*q.elapsed) q.ray=_
  rw [←q.clock.add];rfl

theorem fire (e : Unison.measure q u q.elapsed=false) :
    Watched.Control.First (q.start u) q.due := by
  have p := q.panel u
  have a := (measured q u).trans e
  have g := (Copper.announce p (Copper.clean p.1 q.reserved) a).1
  exact ⟨(hitAt ..).mpr g.1,fun i h x => g.2 i h ((hitAt ..).mp x)⟩

theorem silent (e : Unison.measure q u q.elapsed=true) (i : Nat) :
    ¬Watched.alarm.fires (run (q.start u) i) := by
  have p := q.panel u
  intro h
  have g := (hitAt _ _ _).mp h
  by_cases l : i<q.tick
  · obtain ⟨_,_,_,a⟩ := Copper.clean p.1 q.reserved
    exact a i l g
  rw [show i=q.tick+(i-q.tick) by omega,run_add] at g
  exact (p.block ((measured q u).trans e)).1 _ _ g

theorem failure : Failed (run (q.start u)) 0 ↔ Unison.measure q u q.elapsed=false := by
  have p := q.panel u
  rw [Socket.start,Copper.centered,Socket.station,
    Copper.inTime p (Copper.clean p.1 q.reserved),measured]

end

variable {h : Nat} (z : Fill h)

theorem contact (b : Bool) :
    let q := rig z
    run (row z b) q.tick q.origin=b := by
  dsimp only
  rw [row,Socket.installed,Socket.start,Copper.translate,(rig z).place,measured,calibrated]

theorem heard : Watched.Control.First (row z false) (rig z).due := by
  rw [row,Socket.installed]
  exact fire (rig z) (tape z false) (calibrated z false)

theorem never (t : Nat) : ¬Watched.alarm.fires (run (row z true) t) := by
  rw [row,Socket.installed]
  exact silent (rig z) (tape z true) (calibrated z true) t

theorem reports (b : Bool) :
    Watched.alarm.eventually (row z b) ↔ b=false := by
  cases b
  · exact iff_of_true ⟨_,(heard z).1⟩ rfl
  exact iff_of_false (fun ⟨t,u⟩ => never z t u) (by decide)

theorem clockBreak (b : Bool) :
    Failed (run (row z b)) 0 ↔ b=false := by
  rw [row,Socket.installed,failure,calibrated]

theorem shared {t : Nat} (l : t≤(rig z).tick) {i : Int} (e : i≤41) :
    run (row z false) t i=run (row z true) t i := by
  rw [row,row,Socket.installed,Socket.installed]
  exact Coupler.Copy.shared (rig z) _ _ l e

end Rule30.Copper.Octave
