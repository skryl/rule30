import Rule30.CopperEchoEncode

/-! A late regenerated marker feeds the actual stationary detector. All earlier commands occur on the same live orbit. The exclusive contact has a causal veto. -/
namespace Rule30.Copper.Echo
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age body)
open CTS (Program Config halted)
open Siren (after add)
open GuardFork (blocks zeros)
open Atlas (large span)
set_option maxRecDepth 4096
open Queue.Tower.Sentry.Canal
open Queue.Binary (parse Move)
open Repetition
open Track (Fixture)
variable (p : Program) (w : Word) (a : Bool) (n : Nat)
open Watched (alarm)

theorem exactSignal :
    let s := start p w a
    let x := (encoding p n).row (a::w)
    (alarm.eventually x ↔ Halts CTS.next Atlas.detected s) ∧
    (Failed (run x) 0 ↔ Halts CTS.next Atlas.detected s) ∧
    (Failed (run x) 0 ↔ a=false) := by
  dsimp only
  rw [installed]
  have r := (rig p w a n).layout.decision a true
  simp only [Duo.active,Bool.and_true] at r
  exact ⟨r.1.trans (marker p w a).symm,r.2.trans (marker p w a).symm,r.2⟩

theorem reported :
    let z := rig p w false n
    z.book<z.tick ∧ z.early<z.tick ∧ z.emitted<z.time (z.send+1) ∧
    Queue.Tower.Sentry.Canal.Pulse (run z.seed z.emitted) (41*↑z.links) ∧
    (∀j≤z.links,∀t<z.emitted,¬Queue.Tower.Sentry.Canal.Pulse (run z.seed t) (41*↑j)) ∧
    First z.seed 0 z.date ∧ Broken (run z.seed) 0 (z.date+1) := by
  let z := rig p w false n
  have v := (approach p w false n).2
  exact ⟨z.before,Nat.lt_of_lt_of_le v.1 v.2,z.sourceTime,(z.packet rfl).2,
    fun j l t h => z.blank j t l h,first p w n⟩

theorem veto :
    let z := rig p w false n
    let y := z.layout.trial false true true true
    (∀t,¬hit (y t) 0) ∧
      (∀j v,¬parse z.sender z.rawSize
        (fun i => z.layout.takeoff false true true (i+↑z.tick)) j (false::v)=true) := by
  let z := rig p w false n
  exact ⟨z.layout.blocked false true,z.erasedHead⟩

end Rule30.Copper.Echo
