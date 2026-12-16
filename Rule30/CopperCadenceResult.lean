import Rule30.CopperCadenceQuiet
import Rule30.CopperCadenceInterpreter

/-! A stationary report is a one-sided witness for immediate stop or continuation. The continuation runs the unmodified fixed universal source. Eventual later stops still have no route to this stationary receiver. -/
namespace Rule30.Copper.Cadence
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
open Chant (K wait seedTape extra delta)
open Track (Triple High)
open Track.Latch (Emitter)
set_option Elab.async false
set_option maxRecDepth 4096

variable (P : Word) (n : Nat) (z : Word)

theorem middle :
    let q := rig P n z
    let x := row P n z true
    let y := row P n z false
    spot P n z true (K n)=Chant.port q ∧
    visit P n z true (K n)=q.tick ∧
    run x q.tick (Chant.port q)=true ∧
    Copper.flip (run x q.tick) (Chant.port q)=run y q.tick ∧
    Watched.Control.First x (Chant.due q) ∧
    visit P n z true (K n+10)<Chant.due q ∧
    Chant.due q<visit P n z true (K n+11) ∧
    Chant.due q<visit P n z false 1 ∧
    (∀t,¬Watched.alarm.fires (run y t)) ∧
    (∀t≤q.tick+1,∀i≤41,run x t i=run y t i) :=
  ⟨site P n z,launch P n z,selected P n z,exchange P n z,heard P n z,
    (window P n z).1,(window P n z).2,busy P n z,never P n z,
    fun _ h _ l => Chant.prior (rig P n z) seedTape (request n z) h l⟩

def Claims (b : Bool) (H : Prop) :=
  ((code P n).row (b::z)=row P n z b) ∧
  (∀j,Normal P n z b j (stateAt P n z b j)) ∧
  (∀j,Normal P n z false (startAt n z+j)
    (iterateSource CTS.next (Track.Latch.initial P (word z)) j)) ∧
  ((∃i,Triple (start P n z b) i) ↔ b=true ∨ H) ∧
  ((∃j,∀i,Triple (start P n z b) (j+i) ↔ i%40=0) ↔ b=true ∨ H) ∧
  (Watched.alarm.eventually ((code P n).row (b::z)) ↔ b=true)

theorem certificate {H : Prop} (h : Emitter P (word z) H) (b : Bool) : Claims P n z b H :=
  ⟨mounted P n z b,fun j => normal P n z b j (ready n h b _),
    resumedClock _ _ _ h,outcome n h b,lock n h b,observes P n z b⟩

theorem loss {H : Prop} (h : Emitter P (word z) H) :
    ((∃j,∀i,Triple (start P n z false) (j+i) ↔ i%40=0) ∧
      ¬Watched.alarm.eventually ((code P n).row (false::z))) ↔ H := by
  rw [lock n h, observes]
  simp

theorem fixed {m : Nat} (p : Fin m → Two.Instr (Fin m)) (s : Two.Config (Fin m)) (b : Bool) :
    Claims Track.Latch.Fixed.P n (scriptOf p s) b
      (Halts (Two.step p) (Two.stopped p) s) :=
  certificate _ n _ (program p s) b

end Rule30.Copper.Cadence
