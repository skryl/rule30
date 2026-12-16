import Rule30.CouplerCopyUnique
import Rule30.CopperEchoContact

/-! A genuine miss and its later successful copy on the same Echo run.
At the early collision both data pins are present. No complete gate
at any site can process that collision into a Canal packet. -/
namespace Rule30.Coupler.Copy
open Rotor.Front.Pair.Compass
open Queue.Tower.Sentry.Canal
open Copper
set_option maxRecDepth 4096

theorem trackPulses (z : Track.Fixture) (t : Nat) (i : Int) :
    Queue.Tower.Sentry.Canal.Pulse (run z.seed t) i ↔ Duo.active z.a z.b ∧
      ∃ m : Nat,t=z.emitted+129*m ∧ i=41*↑z.links-41*↑m :=
  dart (z.layout.mounted z.a z.b) (z.layout.positive _)

theorem trackUnique (z : Track.Fixture) (a : Duo.active z.a z.b)
    {t g : Nat} {i : Int} {u v : Bool}
    (r : Dart.Ready (run z.seed t) i g u v) (l : 0<g) :
    Duo.active u v ∧ t=z.tick+z.delay ∧ i=41*↑z.links :=
  uniqueGate (z.layout.mounted z.a z.b) (z.layout.positive _) a r l

variable (p : CTS.Program) (w : Pulse.Word) (a : Bool) (n : Nat)

theorem echo (t : Nat) (i : Int) :
    let z := Echo.rig p w a n
    Queue.Tower.Sentry.Canal.Pulse (run ((Echo.encoding p n).row (a::w)) t) i ↔
      a=false ∧ ∃ m : Nat,t=z.emitted+129*m ∧ i=41*↑z.links-41*↑m := by
  dsimp only
  rw [Echo.installed,trackPulses]
  change Duo.active a true ∧ _ ↔ _
  simp only [Duo.active,Bool.and_true]

theorem missedCrossing :
    let z := Echo.rig p w false n
    let t := z.book+Dart.flight z.gap
    t<z.tick ∧
    Dart.Band (run z.seed t) (z.left+↑(Dart.flight z.gap))
      (z.right-↑(Dart.flight z.gap)) false true ∧
    (∀ s<z.tick,∀ i g,0<g → ∀ u v,¬Dart.Ready (run z.seed s) i g u v) ∧
    (∀ s<z.emitted,∀ i,¬Queue.Tower.Sentry.Canal.Pulse (run z.seed s) i) ∧
    Queue.Tower.Sentry.Canal.Pulse (run z.seed z.emitted) (41*↑z.links) := by
  let z := Echo.rig p w false n
  obtain ⟨h,l,r⟩ := Echo.approach p w false n
  have m : z.early<z.tick := Nat.lt_of_lt_of_le l r
  unfold Track.Fixture.early at m
  have u : 0<z.gap := z.distance.2
  refine ⟨by change z.book+Dart.flight z.gap<z.tick;omega,
    h _ (by change 2*Dart.flight z.gap<z.gap;unfold Dart.flight;omega),?_,?_,(z.packet rfl).2⟩
  · intro s hs i g e u v y
    have q := (trackUnique z rfl y e).2.1
    change s<z.tick at hs
    omega
  intro s hs i y
  obtain ⟨_,j,l,_⟩ := (trackPulses z _ _).mp y
  change s<z.emitted at hs
  omega

end Rule30.Coupler.Copy
