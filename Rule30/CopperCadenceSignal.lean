import Rule30.CopperCadenceClock

/-! A true middle high issues a physical first alarm. Every continuation is rejected, even one eventually producing authentic triples. -/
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

theorem launch : visit P n z true (K n)=(rig P n z).tick :=
  congrArg ((rig P n z).period * ·) ((Chant.rig P n).sync (Chant.meets P n))

theorem alignedSite (q : Socket) (u : Word) :
    (Chant.reader q u).tap (q.command+1)-Chant.base q+↑q.tick=Chant.port q := by
  rw [Chant.tap _ _ (Nat.le_refl _)]
  have := Chant.pos q
  unfold Chant.stationAt Socket.ray at *
  omega

theorem site : spot P n z true (K n)=Chant.port (rig P n z) := by
  rw [spot,launch]
  exact alignedSite (rig P n z) (input n z true)

theorem high (i : Nat) (h : i≤K n) :
    raw P n z true i=true ↔
      i%40=0 ∨ i%40=10 ∨ i%40=20 ∨ i%40=34 := by
  rw [←Track.Latch.high_iff P i]
  have w := head P n z true h (Chant.liveAll P n true _)
  change (iterateSource CTS.next (Track.Latch.seed P) i).tape.head?=some _ at w
  rw [Track.High,w,Option.some.injEq]

theorem selected :
    let q := rig P n z
    run (row P n z true) q.tick (Chant.port q)=true := by
  have w := (high P n z _ (Nat.le_refl _)).mpr (by unfold K wait; omega)
  rw [raw,launch,site] at w
  exact w

theorem blocked :
    let q := rig P n z
    run (row P n z false) q.tick (Chant.port q)=false := by
  dsimp only
  rw [←exchange,Copper.flip,if_pos rfl,selected];rfl

theorem heard : Watched.Control.First (row P n z true) (Chant.due (rig P n z)) :=
  Chant.first (rig P n z) seedTape (selected P n z)

theorem never (t : Nat) : ¬Watched.alarm.fires (run (row P n z false) t) :=
  Chant.silent (rig P n z) (request n z) (blocked P n z) t

theorem observes (b : Bool) :
    Watched.alarm.eventually ((code P n).row (b::z)) ↔ b=true := by
  rw [mounted]
  cases b
  · exact iff_of_false (fun ⟨t,h⟩ => never P n z t h) (by decide)
  exact iff_of_true ⟨_,(heard P n z).1⟩ rfl

end Rule30.Copper.Cadence
